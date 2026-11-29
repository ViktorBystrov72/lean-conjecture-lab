#include <metal_stdlib>
using namespace metal;

struct Wide {
    ulong low;
    ulong high;
};

struct Params {
    ulong base_low;
    ulong base_high;
    ulong first_period;
    ulong first_residue;
    ulong bits;
    ulong residue_count;
    ulong max_steps;
    ulong base_residue;
    ulong period_residue;
    ulong preimage_modulus;
    ulong learn_bits;
};

static bool less_than(Wide a, Wide b) {
    return a.high < b.high || (a.high == b.high && a.low < b.low);
}

static Wide shift_right(Wide x, uint shift) {
    if (shift >= 64) {
        return Wide{x.high >> (shift - 64), 0};
    }
    return Wide{(x.low >> shift) | (x.high << (64 - shift)), x.high >> shift};
}

static uint trailing_zeros(ulong x) {
    uint low = uint(x);
    return low != 0 ? ctz(low) : 32 + ctz(uint(x >> 32));
}

kernel void descent(
    const device uint *residues [[buffer(0)]],
    device uchar *results [[buffer(1)]],
    constant Params &params [[buffer(2)]],
    constant uint *preimage_mask [[buffer(3)]],
    uint tid [[thread_position_in_grid]]
) {
    // A dispatch spans at most 2^20 slots, so only its global period needs 64 bits.
    uint slot = uint(params.first_residue) + tid;
    uint residue_count = uint(params.residue_count);
    uint period_offset = slot / residue_count;
    uint residue = residues[slot % residue_count];
    if (params.preimage_modulus) {
        // The host supplies the first period's base modulo the chosen power of 3.
        uint value = uint(params.base_residue) + period_offset * uint(params.period_residue) + residue;
        uint r = params.preimage_modulus == 729 ? value % 729 : value % 9;
        if (value < residue) {
            // Addition can wrap only for the 32-bit sieve. Restore 2^32 modulo the filter.
            r += uint(params.period_residue);
            if (r >= params.preimage_modulus) r -= uint(params.preimage_modulus);
        }
        if ((preimage_mask[r / 32] >> (r % 32)) & 1) {
            results[tid] = 3;
            return;
        }
    }
    ulong period = params.first_period + period_offset;
    ulong offset = (period << params.bits) + residue;
    ulong low = params.base_low + offset;
    Wide start{low, params.base_high + ulong(low < params.base_low)};
    Wide value = start;
    uint left = uint(params.max_steps);
    uint learn_cutoff = left - uint(params.learn_bits);
    while (left != 0) {
        if ((value.low & 1) == 0) {
            uint zeros = value.low != 0 ? trailing_zeros(value.low) : 64 + trailing_zeros(value.high);
            uint shift = min(zeros, left);
            if (left > learn_cutoff) shift = min(shift, left - learn_cutoff);
            value = shift_right(value, shift);
            left -= shift;
        } else {
            // For odd x, (3x + 1)/2 = x + (x >> 1) + 1.
            Wide divided = shift_right(value, 1);
            ulong next_low = value.low + divided.low + 1;
            ulong carry = ulong(next_low <= value.low);
            ulong next_high = value.high + divided.high + carry;
            if (next_high < value.high) {
                results[tid] = 2;
                return;
            }
            value = Wide{next_low, next_high};
            --left;
        }
        if (less_than(value, start)) {
            results[tid] = params.learn_bits && left >= learn_cutoff ? 5 : 1;
            return;
        }
    }
    results[tid] = 2;
}
