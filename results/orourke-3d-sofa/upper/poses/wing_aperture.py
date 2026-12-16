"""Verify the two endpoint poses and an entire tube of intermediate rotations."""

from fractions import Fraction as F
from itertools import combinations, product


A = (-F(1, 2), -F(101, 100), F(0))
B = (F(1), F(203, 50), F(1))
C = (F(1, 5), -F(1, 20), F(1, 2))
Q = (F(0), F(0), F(1, 2))
HALF_X, HALF_Y = F(1, 60), F(1, 250)
ANGLE_PARAMETER = F(1, 50)
ROW_ERROR = F(1, 1000)
MIN_HEIGHT = F(1, 250)


def yaw(t):
    return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)


def material_transverse(point):
    x, y, z = point
    pitch, kappa = F(600, 10009), F(9991, 10009)
    n, perpendicular = (F(20, 29), F(21, 29)), (-F(21, 29), F(20, 29))
    along_n = kappa * z - pitch * (5 * x + 12 * y) / 13
    along_perpendicular = (12 * x - 5 * y) / 13
    return tuple(along_n * ni + along_perpendicular * fi for ni, fi in zip(n, perpendicular))


def endpoint(t, point):
    cosine, sine = yaw(t)
    x, y, z = point
    return (
        1 + cosine * (x - B[0]) + sine * (y - B[1]),
        MIN_HEIGHT - sine * (x - A[0]) + cosine * (y - A[1]),
        z,
    )


def fits_full_z_slab(point):
    x, y, z = point
    return x <= 1 and 0 <= z <= 1 and 0 <= y <= 6 and (x >= 0 or y <= 1)


def check_segment(p, q):
    assert fits_full_z_slab(p) and fits_full_z_slab(q)
    if p[0] >= 0:
        p, q = q, p
    if p[0] < 0 < q[0]:
        crossing_fraction = -p[0] / (q[0] - p[0])
        assert p[1] + crossing_fraction * (q[1] - p[1]) <= 1
    if p[0] < 0 and q[0] == 0:
        assert q[1] <= 1


def check_endpoints():
    corners = list(product((-HALF_X, HALF_X), (-HALF_Y, HALF_Y), (F(0), F(1))))
    for point in (A, B, C, Q, *corners):
        assert all(-F(3, 200) <= v <= F(197, 200) for v in material_transverse(point))
    for sign in (-1, 1):
        t = sign * ANGLE_PARAMETER
        a, b, c, q = (endpoint(t, point) for point in (A, B, C, Q))
        assert b[0] == 1 and b[2] == 1 and 5 <= b[1] <= 6
        assert a[0] < 0 and a[2] == 0 and 0 <= a[1] <= 1
        assert 0 <= c[0] <= 1 and 0 <= c[1] <= 1
        for left, right in ((a, c), (c, b), (a, q)):
            check_segment(left, right)
        for point in corners:
            projected = endpoint(t, point)
            assert fits_full_z_slab(projected)
            assert sign * projected[0] < 0


def check_intermediate_rotations():
    t_max = ANGLE_PARAMETER
    split = F(3, 1000)
    dx, dy = B[1] - Q[1], Q[1] - A[1]
    x_anchor_error = ROW_ERROR * sum(abs(a - b) for a, b in zip(B, Q))
    y_anchor_error = ROW_ERROR * sum(abs(a - b) for a, b in zip(Q, A))

    # The two rotation rows may move by ROW_ERROR in every entry. The
    # unperturbed z entry is zero, so the full unit z interval is available.
    x_error = x_anchor_error + (1 + ROW_ERROR) * HALF_X
    x_error += (2 * t_max + ROW_ERROR) * HALF_Y + ROW_ERROR / 2

    def y_error(sine_bound):
        return (
            y_anchor_error + (sine_bound + ROW_ERROR) * HALF_X
            + (1 + ROW_ERROR) * HALF_Y + ROW_ERROR / 2
        )

    denominator = 1 + t_max * t_max
    assert 0 < split < t_max < dx
    assert 2 * split * (dx - t_max) / denominator > x_error
    assert (dy - 1 - (dy + 1) * t_max**2) / denominator > y_error(2 * t_max)
    assert (dy - 1 - split - (dy + 1) * split**2) / denominator > y_error(2 * split)


def check_anchor_path():
    # These endpoint formulas also give the continuous translation for
    # the polygonal arc A--C--B throughout the reference rotation.
    cosine_min, _ = yaw(ANGLE_PARAMETER)
    sine_max = 2 * ANGLE_PARAMETER
    assert (B[0] - A[0]) * cosine_min - (B[1] - A[1]) * sine_max > 1
    assert 0 < (B[0] - C[0]) * cosine_min - (B[1] - C[1]) * sine_max
    assert (B[0] - C[0]) + (B[1] - C[1]) * sine_max < 1
    for point, lo, hi in ((C, 0, 1), (B, 5, 6)):
        x, y = point[0] - A[0], point[1] - A[1]
        assert lo <= MIN_HEIGHT + y * cosine_min - x * sine_max
        assert MIN_HEIGHT + y + x * sine_max <= hi


def check_outer_wall_capacity():
    pitch, kappa = F(600, 10009), F(9991, 10009)
    advance, vertical = kappa * F(5, 13), kappa * F(12, 13)
    normal, perpendicular = (F(20, 29), F(21, 29)), (-F(21, 29), F(20, 29))
    crossing = tuple(-kappa * value / advance for value in perpendicular)
    level = tuple(
        (n + pitch * advance / vertical * f) / kappa
        for n, f in zip(normal, perpendicular)
    )
    height_pitch = pitch / vertical
    slope = tuple(z + height_pitch * t for z, t in zip(level, crossing))
    invariant, maximum_length = F(9, 25), F(287, 100)
    assert (F(987, 1000) * maximum_length)**2 > 8

    def moment(offset):
        a, b = slope
        integral = sum(
            (-1)**(j+k) * max(F(0), offset + (-1)**j * a / 2 + (-1)**k * b / 2)**3
            for j, k in product((0, 1), repeat=2)
        )
        return integral / (6 * a * b)

    cap = (moment(invariant) - moment(invariant - pitch * maximum_length)) / pitch
    assert cap == F(118120819628237289391157, 51062096842150290000000)
    assert F(23, 10) < cap < F(2314, 1000)

    # The affine intercepts allow the two ordered wall witnesses and
    # a separate point on z=0 in the same carried material square.
    b = (1 - invariant) / sum(slope)
    crossing_zero = 4 - vertical / advance - b * sum(crossing)
    level_zero = 1 - 2 * height_pitch - b * sum(level)
    assert F(0) < b < F(1, 2)
    assert level_zero + height_pitch * crossing_zero - 2 * height_pitch + pitch / advance == invariant
    a = (-F(49, 100), F(49, 100))
    a_height = 1 + crossing_zero + sum(t * v for t, v in zip(crossing, a))
    a_z = level_zero + sum(z * v for z, v in zip(level, a)) + height_pitch * (a_height - 3)
    assert 0 < a_height < 1 and 0 < a_z < 1
    c = -level_zero / sum(level)
    c_x = (2 - crossing_zero - c * sum(crossing)) * advance / vertical
    assert -F(1, 2) < c < F(1, 2) and 0 < c_x < 1
    return cap


def mean_positive_square(center, amplitude):
    if center <= -amplitude:
        return F(0)
    if center >= amplitude:
        return center*center + amplitude*amplitude/3
    return (center+amplitude)**3/(6*amplitude)


def clear_height_bounds(x, y, z, offsets=(0, 0)):
    def area(half_height, displacement):
        removed = F(0)
        for xi, yi, zi, offset in zip(x, y, z, displacement):
            a, b = abs(xi), abs(zi)
            excess, amplitude = (a+b-1)/2, abs(yi)*half_height
            removed += sum(
                (-1)**(j+l) * mean_positive_square(excess+sign*offset-(j*a+l*b)/2, amplitude)
                for j, l, sign in product((0, 1), (0, 1), (-1, 1))
            )/(2*a*b)
        return 1-removed

    assert x[0]*z[0]*x[1]*z[1] < 0
    section = area(F(0), (0, 0))
    u1 = 2*area(F(1), offsets)
    u125 = F(5, 2)*area(F(5, 4), offsets)
    return F(27, 52)*u1 + F(25, 52)*u125 + F(17439, 35152)*section, \
        F(1131, 1000)*section + F(3, 4)*u1


def check_off_bisector_clear_capacity():
    p, kappa = F(27, 365), F(364, 365)
    u, k = kappa * F(8, 17), kappa * F(15, 17)
    normal, perpendicular = (F(8319, 11681), F(8200, 11681)), (-F(8200, 11681), F(8319, 11681))
    x = tuple((-u * p * n + k * f) / kappa for n, f in zip(normal, perpendicular))
    y = tuple((-k * p * n - u * f) / kappa for n, f in zip(normal, perpendicular))
    z = tuple(kappa * n for n in normal)
    assert u*u + k*k + p*p == 1
    assert normal[1] / normal[0] + F(14, 25)*p > 1
    cap, _ = clear_height_bounds(x, y, z)
    assert cap == F(12006872330206872619319695170442471292863, 5860708163470952058206523749333911142400)
    assert cap < F(2049,1000)
    assert k*(F(58,25)-cap) > F(23,100)
    return cap


def check_placed_wall_chord():
    p, kappa = F(27, 365), F(364, 365)
    u, k = kappa * F(4600, 10529), kappa * F(9471, 10529)
    n, f = (F(8319, 11681), F(8200, 11681)), (-F(8200, 11681), F(8319, 11681))
    x = tuple((-u * p * ni + k * fi) / kappa for ni, fi in zip(n, f))
    y = tuple((-k * p * ni - u * fi) / kappa for ni, fi in zip(n, f))
    z = tuple(kappa * ni for ni in n)
    assert 0 < u < F(12, 25) and k > F(43, 50)
    assert n[1]/n[0] + F(14, 25)*p > 1
    rows = [(u, *x), (k, *y), (p, *z)]
    for i, j in product(range(3), repeat=2):
        assert sum(a*b for a, b in zip(rows[i], rows[j])) == (i == j)
    assert sum(rows[0][i]*(rows[1][(i+1)%3]*rows[2][(i+2)%3]
             - rows[1][(i+2)%3]*rows[2][(i+1)%3]) for i in range(3)) == 1

    axis_x, axis_z = F(7, 5)*u/k, F(3, 4)
    offsets = tuple(-xi*axis_x-zi*axis_z for xi, zi in zip(x, z))
    assert x[0] < 0 and y[0] > 0 and z[0] > 0
    assert -F(1, 2) + 2*y[0] - offsets[0] > F(7, 50)*z[0]
    assert -F(1, 2) + 2*y[0] + z[0] + offsets[0] > -F(97, 100)*x[0]
    check_wall_displacement_polygon(x,y,z)

    def inside_tube(a, b, c):
        return all(abs(xi*a + yi*(b-3) + zi*c + di) <= F(1, 2)
                   for xi, yi, zi, di in zip(x, y, z, offsets))

    assert inside_tube(0, 1, F(1, 2)) and inside_tube(1, 5, 1)
    center_x, center_z = F(197, 400), F(157, 200)
    d_sq = F(3, 400)**2 + F(43, 200)**2
    base, gain = F(71, 250), F(7, 250)
    assert d_sq < (F(1, 2)-base)**2
    assert d_sq + F(1, 4) < (F(7, 8)-base)**2
    assert 38 < F(25, 4)**2
    assert F(3, 8)*F(97, 100)**2/(6+F(25, 4)) > gain
    half = F(9, 50)
    assert 3*half**2 < (base+gain)**2
    for a, b, c in product((center_x-half, center_x+half),
                           (3-half, 3+half), (center_z-half, center_z+half)):
        assert 0 <= a <= 1 and 1 <= b <= 5 and 0 <= c <= 1
        assert inside_tube(a, b, c)
    placed = tuple((xi+zi)/2+di for xi, zi, di in zip(x, z, offsets))
    centered, _ = clear_height_bounds(x, y, z)
    cap, nonlinear = clear_height_bounds(x, y, z, placed)
    assert F(2065, 1000) < centered < F(2066, 1000)
    assert cap < F(2001, 1000) and nonlinear < F(2047, 1000)
    return (2*half)**3, cap


def check_wall_displacement_polygon(x, y, z):
    error = F(1, 20000)
    assert -x[0]+error < F(655, 1000) and z[0]-error > F(710, 1000)
    assert x[1]+error < F(619, 1000) and z[1]+error < F(701, 1000)
    assert 4*(y[0]-error)-1 > F(37, 1000)
    assert 4*(-y[1]-error)-1 > F(431, 1000)
    assert y[0]-error > F(259,1000) and -y[1]-error > F(357,1000)
    joint_x = F(37*701+710*431,655*701+710*619)
    joint_z = (655*joint_x-37)/710
    vertices = [(1,0),(1,F(309,355)),(joint_x,joint_z),(F(431,619),0)]
    for a,b in vertices:
        assert F(9,25) < a <= 1 and 0 <= b <= 1
        assert 655*a-710*b>=37 and 619*a+701*b>=431
        assert ((a-F(4,5))**2+(b-F(43,100))**2)/4 < F(121,500)**2
    radius = F(13,50)
    gain = F(3,8)*F(9,25)**2/(6+F(25,4))
    assert radius < F(1,2)-F(121,500)+gain
    assert F(121,500)**2+F(1,4) < (F(7,8)+gain-radius)**2
    assert 3*F(3,20)**2<radius**2
    check_height_dependent_hole()


def check_height_dependent_hole():
    def intersection(rows):
        matrix = [list(map(F,(*row,cap))) for row,cap in rows]
        for i in range(4):
            pivot = next((j for j in range(i,4) if matrix[j][i]),None)
            if pivot is None:
                return None
            matrix[i],matrix[pivot] = matrix[pivot],matrix[i]
            divisor = matrix[i][i]
            matrix[i] = [v/divisor for v in matrix[i]]
            for j in range(4):
                if j != i:
                    factor = matrix[j][i]
                    matrix[j] = [a-factor*b for a,b in zip(matrix[j],matrix[i])]
        return tuple(row[-1] for row in matrix)

    walls = []
    for i,sign in product(range(4),(-1,1)):
        row = tuple(sign if j==i else 0 for j in range(4))
        walls.append((row,max(0,sign)))
    walls += [((-655,710,259,259),-37),((-619,-701,357,357),-431)]
    vertices = set()
    for rows in combinations(walls,4):
        vertex = intersection(rows)
        if vertex is not None and all(sum(a*b for a,b in zip(vertex,row))<=cap for row,cap in walls):
            vertices.add(vertex)
    assert len(vertices)==14
    slacks = []
    for x,z,bottom,top in vertices:
        radius = F(1,2)+F(3,8)*(bottom+top)
        dx = abs(F(41,100)-x/2)+F(16,100)
        dy = abs((top-bottom)/2)+F(22,100)
        dz = abs(F(78,100)-(1-z/2))+F(15,100)
        slacks.append(radius**2-dx**2-dy**2-dz**2)
    assert min(slacks)==F(11,5000)


if __name__ == "__main__":
    check_endpoints()
    check_anchor_path()
    check_intermediate_rotations()
    print(f"excluded common-mask volume: {4 * HALF_X * HALF_Y}")
    print(f"outer-wall capacity: {check_outer_wall_capacity()}")
    print(f"off-bisector clear capacity: {check_off_bisector_clear_capacity()}")
    cube, clear = check_placed_wall_chord()
    print(f"excluded placed wall-chord cube volume: {cube}")
    print(f"placed wall-chord clear capacity: {clear}")
