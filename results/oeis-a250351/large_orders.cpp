// Optional C++20 verifier for the large binary certificates of A250351.
// Build with c++ -std=c++20 -O3 -pthread large_orders.cpp -o large_orders.
#include "binary.hpp"
#include "binary_polynomials.hpp"

#include <atomic>
#include <barrier>
#include <iostream>
#include <random>
#include <string>
#include <system_error>
#include <thread>

namespace {
using namespace a250351;

// A tile holds four channels on 16 mask bits. Each word covers
// 64 masks. The four planes occupy 32 KiB together.
constexpr int words = 1 << 10;
struct alignas(128) Tile {
    Word p[words], s[words], t[words], u[words];

    template<int index>
    void within() {
        // The same local() map as in binary.hpp, with the two halves
        // of each word selected on output instead of on input.
        constexpr int r = 1 << index;
        constexpr Word m = ~Word(0) / ((Word(1) << r) + 1);
        for (int i = 0; i < words; ++i) {
            const Word a = p[i], c = s[i], f = t[i], h = u[i];
            const Word ac = a^c, af = a^f, cf = c^f;
            p[i] = (((ac^f) >> r) & m) | (ac & ~m);
            s[i] = ((ac^f^((c^h) >> r)) & m) | ((af^(ac << r)) & ~m);
            t[i] = ((c^h^((f^h) >> r)) & m) | ((cf^(af << r)) & ~m);
            u[i] = ((f^h^(h >> r)) & m) | ((f^(cf << r)) & ~m);
        }
    }

    void step(int index) {
        switch (index) {
        case 0: return within<0>();
        case 1: return within<1>();
        case 2: return within<2>();
        case 3: return within<3>();
        case 4: return within<4>();
        case 5: return within<5>();
        }
        const int stride = 1 << (index-6);
        for (int b = 0; b < words; b += 2*stride)
            for (int i = b; i < b+stride; ++i) {
                int j = i+stride;
                Channel lo{p[i], s[i], t[i], u[i]}, hi{p[j], s[j], t[j], u[j]};
                local(lo, hi);
                p[i] = lo.p; s[i] = lo.s; t[i] = lo.t; u[i] = lo.u;
                p[j] = hi.p; s[j] = hi.s; t[j] = hi.t; u[j] = hi.u;
            }
    }
};

// The two diagonal readouts, restricted to a tile.
struct Projection {
    using Masks = std::vector<std::uint16_t>;
    Masks fixed, edge;

    static Word parity(const Masks& masks, const Tile& x) {
        Word r = 0;
        for (int i : masks) r ^= x.p[i/64] >> (i%64);
        return r & 1;
    }

    Word operator()(const Tile& x) const {
        return parity(fixed, x) | (parity(edge, x) << 1);
    }
};

struct Stage {
    int first, end, shift;
};

class Transfer {
    int k, count;
    Bits p, s, t, u;
    std::vector<Stage> stages;
    std::vector<Projection> readout;

    // In a stage with shift q the tile varies bits [0,11) and
    // [11+q,16+q). The other k-16 bits, in order, form its number.
    // Hence each group of 32 words is contiguous in the main array.
    template<bool store>
    void move(Tile& x, int tile, int q) {
        const int base = ((tile & ((1 << q)-1)) | ((tile >> q) << (5+q))) << 5;
        const int length = q ? 32 : words;
        for (int i = 0; i < words; i += length) {
            const int j = base+(i << q);
            auto copy = [&](Bits& all, Word* part) {
                if constexpr (store) std::copy_n(part+i, length, all.data()+j);
                else std::copy_n(all.data()+j, length, part+i);
            };
            copy(p, x.p);
            copy(s, x.s);
            copy(t, x.t);
            copy(u, x.u);
        }
    }

    Word update(Tile& x, int tile, Stage stage) {
        move<false>(x, tile, stage.shift);
        Word out = 0;
        for (int i = stage.first; i < stage.end; ++i) {
            out ^= readout[tile*k+i](x) << (2*i);
            x.step(i-stage.shift);
        }
        move<true>(x, tile, stage.shift);
        return out;
    }

public:
    explicit Transfer(int width) :
        k(width), count(1 << (k-16)), p(1 << (k-6)), s(p.size()),
        t(p.size()), u(p.size()), readout(count*k) {
        p.back() = Word(1) << 63;
        // The first stage updates all 16 local bits. Each later
        // stage updates up to five new bits. A short final stage
        // overlaps earlier bits in storage but never updates them twice.
        stages.push_back({0, 16, 0});
        for (int i = 16; i < k; i += 5) {
            int end = std::min(i+5, k);
            stages.push_back({i, end, end-16});
        }
        const Middle middle(k);
        for (auto [first, end, q] : stages)
            for (int i = first; i < end; ++i) {
                Readout r(middle, k, i);
                for (bool odd : {false, true})
                    for (int a : odd ? r.edge : r.fixed) {
                        int tile = ((a >> 11) & ((1 << q)-1)) | ((a >> (16+q)) << q);
                        int mask = (a & 2047) | (((a >> (11+q)) & 31) << 11);
                        auto& out = readout[tile*k+i];
                        (odd ? out.edge : out.fixed).push_back(std::uint16_t(mask));
                    }
            }
    }

    Vector terms(int length, int workers) {
        const int cycles = (k+length+2*k-1)/(2*k);
        std::vector<std::atomic<Word>> result(cycles);
        workers = std::min(workers, count);
        std::atomic<int> next{0};
        const int block = count >= 4*workers ? 4 : 1;
        std::barrier barrier(workers, [&]() noexcept { next.store(0); });
        auto work = [&] {
            Tile x;
            for (int c = 0; c < cycles; ++c) {
                Word bits = 0;
                for (Stage stage : stages) {
                    // All writes in a stage are to disjoint words.
                    // Finish the stage before changing the partition.
                    for (;;) {
                        int start = next.fetch_add(block, std::memory_order_relaxed);
                        if (start >= count) break;
                        for (int j = start; j < std::min(count, start+block); ++j)
                            bits ^= update(x, j, stage);
                    }
                    barrier.arrive_and_wait();
                }
                result[c].fetch_xor(bits, std::memory_order_relaxed);
            }
        };
        std::vector<std::thread> pool;
        pool.reserve(workers-1);
        try {
            for (int i = 1; i < workers; ++i) pool.emplace_back(work);
        } catch (const std::system_error&) {
            // Continue with the threads that could be started.
            for (int i = int(pool.size())+1; i < workers; ++i) barrier.arrive_and_drop();
        }
        work();
        for (auto& worker : pool) worker.join();

        // Cycle c produces coefficients 2kc-k through 2kc+k-1.
        Vector out(length);
        for (int j = 0; j < length; ++j) {
            int index = (j+k)/(2*k), shift = (j+k)%(2*k);
            out[j] = (result[index].load(std::memory_order_relaxed) >> shift) & 1;
        }
        return out;
    }
};

void check_search(const Vector& a, int d, const Vector& expected) {
    auto q = gf2::search(a, d);
    require(q == expected && binary_verify(a, q, d) == 1, "witness mismatch");
    require(gf2::verify(a, q, d), "convolution mismatch");
    Vector damaged = a;
    damaged[q.size()+d-2] ^= 1;
    require(!gf2::verify(damaged, q, d), "accepted corrupt final bit");
}

void self_test() {
    std::mt19937_64 rng(501128);
    for (int i = 0; i < 80; ++i) {
        Bits a(1+rng()%100), b(1+rng()%100), expected;
        for (Word& x : a) x = rng();
        for (Word& x : b) x = rng();
        for (int j = 0; j < int(b.size()); ++j)
            for (Word t = b[j]; t; t &= t-1)
                gf2::add(expected, a, 64*j+std::countr_zero(t));
        require(expected == gf2::multiply(a, b), "binary product mismatch");
    }
    for (int d : {2, 63, 64, 65, 127, 384, 385, 386, 1024, 3072, 5000}) {
        Vector a(2*d-1), q;
        for (int trial = 0; q.empty() && trial < 64; ++trial) {
            for (auto& x : a) x = rng() >> 63;
            try {
                q = binary_witness(a, d);
            } catch (const std::runtime_error&) {
                // The leading d by d Hankel matrix may be singular.
            }
        }
        require(!q.empty(), "missing test witness");
        check_search(a, d, q);
    }
    std::cout << "binary products, search and negative tests PASS" << std::endl;

    for (int k : {16, 17, 19, 21, 22, 24, 25, 26}) {
        const int n = k <= 21 ? 731 : 4*k+3;
        auto a = binary_terms(k, n);
        require(a == Transfer(k).terms(n, 3), "tiled transfer mismatch");
        std::cout << "k=" << k << " transfer PASS" << std::endl;
    }
    for (int k : {11, 16}) {
        const int d = 3 << (k-2);
        auto a = binary_terms(k, 2*d-1);
        if (k%2) a = positive_even(a);
        const int target = k%2 ? d/2 : d;
        check_search(a, target, binary_witness(a, target));
    }
    std::cout << "full and shortened windows PASS" << std::endl;
}

void certify(int k, Vector a) {
    const int d = 3 << (k-2);
    require(int(a.size()) == 2*d-1, "incomplete series");
    const int w = k+1;
    require(a[0] == 1 && a[1] == Coeff(w%2) && a[2] == Coeff(w*w%2) &&
            a[3] == Coeff((w*w*w-k+1)%2), "wrong initial terms");
    if (k%2) a = positive_even(a);
    const int target = k%2 ? d/2 : d;
    auto q = gf2::search(a, target);
    require(gf2::verify(a, q, target), "no binary certificate for this order");
    auto ell = (k%2 ? 2 : 1)*q.size()-1;
    std::cout << "k=" << k << " p=2 order=" << d << " ell=" << ell
              << " last=1" << std::endl;
}

int number(const std::string& text) {
    require(!text.empty() && text.find_first_not_of("0123456789") == std::string::npos,
            "expected a positive integer");
    return std::stoi(text);
}
}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc == 1) {
            self_test();
            return 0;
        }
        const int k = number(argv[1]);
        const int workers = argc > 2 ? number(argv[2]) : 1;
        require(argc <= 3 && 19 <= k && k <= 26 && k != 21 &&
                1 <= workers && workers <= 32,
                "usage: large_orders width [threads] (19..26 except 21, 1..32 threads)");
        const int d = 3 << (k-2);
        certify(k, Transfer(k).terms(2*d-1, workers));
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
