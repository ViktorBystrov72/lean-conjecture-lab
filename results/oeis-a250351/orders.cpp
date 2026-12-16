// Lower bounds for the recurrence orders of OEIS A250351, widths 2 through 26.
// Build with c++ -std=c++17 -O3 orders.cpp -o orders. No external libraries.
#include "binary.hpp"

#include <iostream>
#include <string>
#include <type_traits>

namespace {
using namespace a250351;

constexpr Coeff prime = 65521;
constexpr int max_width = 26;

// Write the input as a + x_1 b. The two outputs (new slot absent/present)
// start at a+b. For each unchanged variable x, update
//   low += x * high, high += x * b.
// This gives low = (1+s)(a+b) + e_2 b and high = a+b+s b.
// The smallest five strides have fixed bounds to help vectorization.
template<int bit, class T>
void add_bits(T* low, T* high, const T* b, int size) {
    if constexpr (bit > 1) add_bits<bit/2>(low, high, b, size);
    for (int j = bit; j < size; j += 2*bit)
        for (int i = j; i < j+bit; ++i) {
            low[i] += high[i-bit];
            high[i] += b[i-bit];
        }
}

template<class T>
void apply_bits(T* low, T* high, const T* b, int size, int bit) {
    for (; bit < size; bit *= 2)
        for (int j = bit; j < size; j += 2*bit)
            for (int i = j; i < j+bit; ++i) {
                low[i] += high[i-bit];
                high[i] += b[i-bit];
            }
}

template<Coeff modulus, class T>
void step(const T* input, T* low, T* b, int size) {
    T* high = low + size;
    // Steps involving only the low bits can be done in cache-sized blocks.
    const int block = std::min(4096, size);
    for (int j = 0; j < size; j += block) {
        for (int i = j; i < j+block; ++i) {
            b[i] = input[2*i+1];
            low[i] = high[i] = input[2*i] + b[i];
        }
        if (block >= 32) {
            add_bits<16>(low+j, high+j, b+j, block);
            apply_bits(low+j, high+j, b+j, block, 32);
        } else apply_bits(low+j, high+j, b+j, block, 1);
    }
    apply_bits(low, high, b, size, block);
    for (int i = 0; i < 2*size; ++i) low[i] %= modulus;
}

// Before reduction each entry sums at most 2 + 2(k-1) + binom(k-1,2)
// residues. At k=21, p=251 the maximum is 58000, which fits in 16 bits.
template<Coeff modulus, class T = Coeff>
Vector terms(int k, int length) {
    const int size = 1 << (k-1);
    std::vector<T> state(2*size), next(2*size), b(size);
    Vector a(length);
    state.back() = 1;
    for (int n = -k; n < length; ++n) {
        if (n >= 0) a[n] = state[0];
        step<modulus>(state.data(), next.data(), b.data(), size);
        state.swap(next);
    }
    return a;
}

template<Coeff modulus>
Coeff inverse(Coeff x) {
    Word y = 1;
    for (unsigned e = modulus - 2; e; e >>= 1) {
        if (e & 1) y = y * x % modulus;
        x = Word(x) * x % modulus;
    }
    return static_cast<Coeff>(y);
}

// Stop Berlekamp--Massey just before the first increase to d.
// Only the separate convolution check below is needed for the proof.
template<Coeff modulus>
Vector witness(const Vector& input, int d) {
    using Item = std::conditional_t<(modulus <= 251), std::uint8_t, Coeff>;
    const std::vector<Item> a(input.begin(), input.end());
    std::vector<Item> q(d), old(d), temp(d);
    q[0] = old[0] = 1;
    int length = 0, previous = 0, last = -1;
    Coeff scale = 1;
    for (int i = 0; i < int(a.size()); ++i) {
        // 65536 * 250^2 fits in 32 bits. With p=65521 use 64 bits.
        Word dot = 0;
        if constexpr (modulus <= 251) {
            for (int t = 0; t <= length; t += 65536) {
                Coeff sum = 0;
                const int end = std::min(t + 65536, length + 1);
                for (int j = t; j < end; ++j) sum += Coeff(q[j]) * a[i-j];
                dot += sum;
            }
        } else {
            for (int j = 0; j <= length; ++j) dot += Word(q[j]) * a[i-j];
        }
        Coeff error = dot % modulus;
        if (!error) continue;
        if (i + 1 - length == d) {
            q.resize(length + 1);
            return Vector(q.begin(), q.end());
        }
        require(previous + i - last < d, "candidate too long");
        if (2*length <= i) std::copy_n(q.begin(), length + 1, temp.begin());
        Coeff factor = Word(modulus - error) * scale % modulus;
        for (int j = 0; j <= previous; ++j) {
            auto& x = q[i-last+j];
            if constexpr (modulus <= 251) {
                const std::uint16_t y = x + factor * old[j];
                x = y % modulus;
            } else {
                x = (x + Word(factor) * old[j]) % modulus;
            }
        }
        if (2*length <= i) {
            previous = length;
            old.swap(temp);
            length = i + 1 - length;
            last = i;
            scale = inverse<modulus>(error);
        }
    }
    throw std::runtime_error("no witness at this prime");
}

// Compute the coefficient window [L,L+d) of q(z) sum a_n z^n.
// Its only nonzero entry must be the last. Any recurrence of order
// less than d would force that entry to be zero as well.
Coeff verify(const Vector& a, const Vector& q, int d, Coeff modulus) {
    const int L = int(q.size()) - 1;
    require(0 <= L && L < d && int(a.size()) >= L + d, "bad witness length");
    // For k <= 18, d * 65520^2 < 2^50. At k=21, d * 250^2 < 2^37.
    // Computing a block of coefficients at a time keeps the sums in cache.
    constexpr int block = 4096;
    std::vector<Word> out(block);
    Coeff tail = 0;
    for (int t = 0; t < d; t += block) {
        const int count = std::min(block, d - t);
        std::fill(out.begin(), out.end(), 0);
        for (int j = 0; j <= L; ++j)
            for (int i = 0; i < count; ++i) out[i] += Word(q[j]) * a[t+i+L-j];
        for (int i = 0; i < count; ++i) {
            const Coeff value = out[i] % modulus;
            if (t+i == d-1) tail = value;
            else require(value == 0, "nonzero early entry");
        }
    }
    return tail;
}

// Compare the local and ordinary transfers on smaller windows.
// Width 10 has full order at both small primes.
void check_small_primes() {
    constexpr int D = 3 << 8;
    for (int k = 6; k <= 10; ++k) {
        auto a = binary_terms(k, 2*D - 1);
        require(a == terms<2>(k, 2*D - 1), "binary transfer mismatch");
        if (k == 10) {
            auto q = binary_witness(a, D);
            require(q == witness<2>(a, D), "binary search mismatch");
            require(binary_verify(a, q, D) == 1 && verify(a, q, D, 2) == 1,
                    "binary verification failed");
            auto b = terms<251, std::uint16_t>(k, 2*D - 1);
            require(b == terms<251>(k, 2*D - 1), "small-prime transfer mismatch");
            require(verify(b, witness<251>(b, D), D, 251) != 0,
                    "small-prime verification failed");
        }
    }
    const auto a = binary_terms(11, 4*D - 1);
    require(a == terms<2>(11, 4*D - 1), "odd-width transfer mismatch");
    const auto half = positive_even(a);
    const auto v = binary_witness(half, D);
    require(binary_verify(half, v, D) == 1, "short binary verification failed");
    Vector lifted(2*v.size());
    for (std::size_t i = 0; i < v.size(); ++i) lifted[2*i] = v[i];
    require(verify(a, lifted, 2*D, 2) == 1, "lifted binary verification failed");
}

int width(const std::string& text) {
    require(!text.empty() && text.find_first_not_of("0123456789") == std::string::npos,
            "width must be an integer");
    return std::stoi(text);
}

void certify(int k) {
    const int d = 3 << (k - 2);
    const Coeff p = k == 21 ? 251 : (k > 18 ? 2 : prime);
    Vector a;
    if (p == 2) a = binary_terms(k, 2*d-1);
    else if (p == 251) a = terms<251, std::uint16_t>(k, 2*d-1);
    else a = terms<prime>(k, 2*d-1);
    const Coeff w = k + 1;
    require(a[0] == 1 && a[1] == w % p && a[2] == w*w % p &&
            a[3] == (w*w*w - (k-1)) % p, "wrong initial terms");
    Vector q;
    Coeff tail;
    const bool shorten = p == 2 && k % 2 == 1;
    if (p == 2) {
        if (shorten) a = positive_even(a);
        const int target = shorten ? d/2 : d;
        q = binary_witness(a, target);
        tail = binary_verify(a, q, target);
    } else {
        q = p == 251 ? witness<251>(a, d) : witness<prime>(a, d);
        tail = verify(a, q, d, p);
    }
    require(tail != 0, "zero last entry");
    const auto ell = (shorten ? 2 : 1)*q.size() - 1;
    std::cout << "k=" << k << " p=" << p << " order=" << d
              << " ell=" << ell << " last=" << tail << std::endl;
}
}  // namespace

int main(int argc, char** argv) {
    try {
        const int first = argc == 1 ? 2 : width(argv[1]);
        const int last = argc == 1 ? 12 : (argc == 2 ? first : width(argv[2]));
        require(argc <= 3 && 2 <= first && first <= last && last <= max_width,
                "usage: orders [first [last]] with 2 <= first <= last <= 26");
        check_small_primes();
        for (int k = first; k <= last; ++k) certify(k);
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
