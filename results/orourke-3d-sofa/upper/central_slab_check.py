"""Exact upper bound for the mass in a centered unit slab of a displaced cube."""
from math import isqrt


def cap_numerator(x, widths):
    """Inclusion-exclusion for the positive-part cubic of a sum of uniforms."""
    a, b, c = widths
    positive_cube = lambda t: max(0, t)**3
    return (positive_cube(x) - positive_cube(x-a) - positive_cube(x-b) - positive_cube(x-c)
            + positive_cube(x-a-b) + positive_cube(x-a-c) + positive_cube(x-b-c)
            - positive_cube(x-a-b-c))


def main():
    n = 512
    count = 0
    smallest_numerator, smallest_denominator = 1, 1
    for i in range(n):
        a = 2*i+1
        for j in range(i+1):
            b = 2*j+1
            if i*i+j*j > n*n:
                continue
            # Include every closed grid box meeting the unit sphere and c <= 1/sqrt(2).
            lower = max(0, isqrt(max(0,n*n-(i+1)**2-(j+1)**2))-1)
            upper = min(isqrt(n*n-i*i-j*j), isqrt(n*n//2))
            for k in range(lower,upper+1):
                if (i+1)**2+(j+1)**2+(k+1)**2 < n*n:
                    continue
                count += 1
                c = 2*k+1
                # Midpoint components are (a,b,c)/(2n). In those units,
                # enlarging each end of the tested slab by 3 covers coefficient
                # and translation errors, bounded by 3/2+2*(3/10).
                half_width = n+3
                center = 10*(a+b+c)-20*half_width
                shift = 6*(a-b)
                widths = (20*a,20*b,20*c)
                lost = (cap_numerator(center-shift,widths)
                        + cap_numerator(center+shift,widths))
                denominator = 6*widths[0]*widths[1]*widths[2]
                if lost*smallest_denominator < smallest_numerator*denominator:
                    smallest_numerator,smallest_denominator = lost,denominator
    # Less than 23/25 of each cube can lie in the slab.
    assert 25*smallest_numerator > 2*smallest_denominator
    print("Normal boxes:",count)
    print("Cube mass at most:",str(smallest_denominator-smallest_numerator)
          + "/" + str(smallest_denominator))


if __name__ == "__main__":
    main()
