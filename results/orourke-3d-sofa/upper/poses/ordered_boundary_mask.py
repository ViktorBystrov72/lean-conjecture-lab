"""Exact outward volume near equality in the common-midpoint bound."""

import argparse
from fractions import Fraction as F
from itertools import product
from typing import NamedTuple


Interval = tuple[F, F]
GL = (F(24, 25), F(7, 25))
GR = (GL[0], -GL[1])
INDEPENDENT_SLACK = F(1, 100)
SHARED_SLACK = F(1, 50)
TOLERANCE = F(1, 4000)
DEFECT_COUNT = 9


def interval(value, radius=F(0)):
    return value-radius, value+radius


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def subtract(a, b):
    return a[0]-b[1], a[1]-b[0]


def multiply(a, b):
    products = [x*y for x, y in product(a, b)]
    return min(products), max(products)


def scale(c, a):
    return multiply(interval(c), a)


def dot(row, point):
    terms = [multiply(a, b) for a, b in zip(row, point)]
    return sum(a for a, _ in terms), sum(b for _, b in terms)


def reference_rows():
    pitch, transverse = F(600, 10009), F(9991, 10009)
    u, v = F(8319, 11681), F(8200, 11681)
    e = (transverse, -pitch*u, -pitch*v)
    f = (F(0), -v, u)
    return (
        tuple((5*a+12*b)/13 for a, b in zip(e, f)),
        tuple((12*a-5*b)/13 for a, b in zip(e, f)),
        (pitch, transverse*u, transverse*v),
    )


class Mark(NamedTuple):
    center: Interval
    span: Interval
    midpoint_gradient: tuple[Interval, Interval]
    half_span_gradient: tuple[Interval, Interval]


REFERENCE_ROWS = reference_rows()
A, B = GL
FX, FY, FZ = (row[0]+A*row[1] for row in REFERENCE_ROWS)
OPTIMUM = FX+4*FY-A
GEOMETRY_ERROR = (12+8*A)*TOLERANCE
FRAME = tuple(tuple(interval(entry,TOLERANCE) for entry in row) for row in REFERENCE_ROWS)
MIDPOINT_GRADIENT = (interval(F(0),TOLERANCE),)*2
LEFT_GRADIENT = tuple(interval(entry,TOLERANCE) for entry in GL)
RIGHT_GRADIENT = tuple(interval(entry,TOLERANCE) for entry in GR)
LEFT_ROW = tuple(subtract(j,g) for j,g in zip(MIDPOINT_GRADIENT,LEFT_GRADIENT))
RIGHT_ROW = tuple(subtract(j,g) for j,g in zip(MIDPOINT_GRADIENT,RIGHT_GRADIENT))
ROW_DIFFERENCE = tuple(subtract(left,right) for left,right in zip(LEFT_ROW,RIGHT_ROW))
# c_i = sqrt(2) times the norm of its half-span gradient.
WINDOW_LENGTH = F(14143,10000)*(1+F(3,2)*TOLERANCE)


def balance_intervals(radius, step):
    lo = -radius
    while lo < radius:
        hi = min(lo+step,radius)
        yield lo,hi
        lo = hi


def check_station_range(largest_span):
    # The first outer interval bounds every material station in [-3,3].
    if (largest_span+A+B+4*TOLERANCE)/2 > 3:
        raise ArithmeticError("material station range exceeds its enclosure")


def independent_defect_enclosures(balance_step):
    budget = INDEPENDENT_SLACK+GEOMETRY_ERROR
    x = (1-budget/(-FX), F(1))
    y = (F(4), 4+budget/FY)
    z = (F(0), budget/FZ)
    _, u, v = (dot(column, (x,y,z)) for column in zip(*FRAME))
    m1 = subtract(scale(F(1,2),subtract(interval(1),u)), (F(0),budget/(2*A)))
    va_first = subtract(m1,scale(F(1,2),u))
    m2_radius = (1-max(F(0),v[0],-v[1]))/2
    imbalance_error = 4*TOLERANCE+budget
    # The half-difference of the intercepts is 2*b*m2 up to this error.
    imbalance_radius = 2*B*m2_radius+imbalance_error
    mean_span = (OPTIMUM-GEOMETRY_ERROR,OPTIMUM+INDEPENDENT_SLACK)
    check_station_range(mean_span[1]+imbalance_radius)
    for balance in balance_intervals(imbalance_radius,balance_step):
        m2_outer = scale(1/(2*B),add(balance,interval(F(0),imbalance_error)))
        m2 = (max(-m2_radius,m2_outer[0]),min(m2_radius,m2_outer[1]))
        if m2[0]>m2[1]:
            continue
        va = (va_first,subtract(m2,scale(F(1,2),v)))
        span1,span2 = subtract(mean_span,balance),add(mean_span,balance)
        sa = add(add(scale(F(-1,2),span1),dot(LEFT_ROW,va)),(F(0),2*budget))
        lower_witness = (sa,*va)
        shift = (
            scale(-1,dot(FRAME[0],lower_witness)),
            subtract((1-budget/FY,F(1)),dot(FRAME[1],lower_witness)),
            subtract(subtract(interval(1),z),dot(FRAME[2],lower_witness)),
        )
        second_center = add(add(balance,dot(ROW_DIFFERENCE,va)),interval(F(0),2*budget))
        marks = (
            Mark(interval(0),span1,MIDPOINT_GRADIENT,LEFT_GRADIENT),
            Mark(second_center,span2,MIDPOINT_GRADIENT,RIGHT_GRADIENT),
        )
        yield FRAME,shift,marks,WINDOW_LENGTH


class DefectForm(NamedTuple):
    offset: Interval
    coefficients: tuple[Interval, ...]

    @classmethod
    def constant(cls,bound):
        return cls(bound,(interval(0),)*DEFECT_COUNT)

    @classmethod
    def basis(cls,index):
        return cls(interval(0),tuple(interval(int(i==index)) for i in range(DEFECT_COUNT)))

    def __add__(self,other):
        return DefectForm(add(self.offset,other.offset),
                         tuple(add(a,b) for a,b in zip(self.coefficients,other.coefficients)))

    def times(self,coefficient):
        return DefectForm(multiply(self.offset,coefficient),
                         tuple(multiply(a,coefficient) for a in self.coefficients))

    def __sub__(self,other):
        return self+other.times(interval(-1))

    def enclosure(self,budget):
        lo = min(0,*(a for a,_ in self.coefficients))
        hi = max(0,*(b for _,b in self.coefficients))
        return self.offset[0]+budget*lo,self.offset[1]+budget*hi


def dot_forms(row,forms):
    zero = DefectForm.constant(interval(0))
    return sum((form.times(coefficient) for coefficient,form in zip(row,forms)),zero)


def shared_defect_enclosures(balance_step):
    constant = DefectForm.constant
    budget = SHARED_SLACK+GEOMETRY_ERROR
    defects = tuple(DefectForm.basis(i) for i in range(DEFECT_COUNT))
    # Split the height defect at the two wall supports. Each marked end
    # contributes half of its unused length to the same budget.
    dx,dy_lower,dy_upper,dz,dm,left1,right1,left2,right2 = defects
    x = constant(interval(1))+dx.times(interval(1/FX))
    y = constant(interval(4))+(dy_lower+dy_upper).times(interval(1/FY))
    z = dz.times(interval(1/FZ))
    y_lower = constant(interval(1))-dy_lower.times(interval(1/FY))
    u,v = (dot_forms(column,(x,y,z)) for column in tuple(zip(*FRAME))[1:])
    v_range = v.enclosure(budget)
    m2_radius = (1-max(0,v_range[0],-v_range[1]))/2
    imbalance_radius = 2*B*m2_radius+4*TOLERANCE+budget
    mean_span = (OPTIMUM-GEOMETRY_ERROR,OPTIMUM+SHARED_SLACK)
    check_station_range(mean_span[1]+imbalance_radius)
    mean_form = sum(defects,constant(interval(OPTIMUM,GEOMETRY_ERROR)))
    va_first = constant(interval(F(1,2)))-u-dm.times(interval(1/(2*A)))
    end_difference = (left2+right2)-(left1+right1)
    m2_correction = (end_difference+constant(interval(0,4*TOLERANCE))).times(interval(1/(2*B)))
    for balance in balance_intervals(imbalance_radius,balance_step):
        difference = constant(balance)
        m2 = difference.times(interval(1/(2*B)))-m2_correction
        va = (va_first,m2-v.times(interval(F(1,2))))
        sa = (mean_form-difference).times(interval(F(-1,2)))+dot_forms(LEFT_ROW,va)+left1.times(interval(2))
        lower_witness = (sa,*va)
        x_shift = dot_forms(FRAME[0],lower_witness).times(interval(-1))
        y_shift = y_lower-dot_forms(FRAME[1],lower_witness)
        z_shift = constant(interval(1))-z-dot_forms(FRAME[2],lower_witness)
        center = difference+dot_forms(ROW_DIFFERENCE,va)+(left1-left2).times(interval(2))
        marks = (
            Mark(interval(0),subtract(mean_span,balance),MIDPOINT_GRADIENT,LEFT_GRADIENT),
            Mark(center.enclosure(budget),add(mean_span,balance),MIDPOINT_GRADIENT,RIGHT_GRADIENT),
        )
        shift = tuple(row.enclosure(budget) for row in (x_shift,y_shift,z_shift))
        yield FRAME,shift,marks,WINDOW_LENGTH


def intersection(first, second):
    pieces = []
    for (a,b),(c,d) in product(first,second):
        lo,hi = max(a,c),min(b,d)
        if lo < hi:
            pieces.append((lo,hi))
    merged = []
    for lo,hi in sorted(pieces):
        if merged and merged[-1][1] >= lo:
            merged[-1] = (merged[-1][0],max(merged[-1][1],hi))
        else:
            merged.append((lo,hi))
    return merged


def enlarge_wall(row, base, limit, station_range):
    # The true first coefficient may vary across its parameter interval.
    midpoint = (row[0]+row[1])/2
    error = (row[1]-row[0])/2 * max(map(abs,station_range))
    upper = limit-base[0]+error
    lo,hi = station_range
    if midpoint > 0:
        hi = min(hi,upper/midpoint)
    elif midpoint < 0:
        lo = max(lo,upper/midpoint)
    elif upper < 0:
        return []
    return [(lo,hi)] if lo < hi else []


def clip_world(mask, frame, base, walls, station_range):
    for index,sign,limit in walls:
        wall = enlarge_wall(scale(sign,frame[index][0]),scale(sign,base[index]),
                            limit,station_range)
        mask = intersection(mask,wall)
    return mask


def volume_cap(mesh, enclosure, end_bands=False):
    frame, shift, marks, window_length = enclosure
    station_range = (F(-3),F(3))
    total = F(0)
    for i,j in product(range(mesh),repeat=2):
        cell = tuple((F(t,mesh)-F(1,2),F(t+1,mesh)-F(1,2)) for t in (i,j))
        mask = [station_range]
        lower = [station_range]
        upper = [station_range]
        for mark in marks:
            midpoint = add(mark.center,dot(mark.midpoint_gradient,cell))
            half_span = add(scale(F(1,2),mark.span),dot(mark.half_span_gradient,cell))
            left,right = subtract(midpoint,half_span),add(midpoint,half_span)
            windows = [(left[0],min(left[1]+window_length,right[1])),
                       (max(left[0],right[0]-window_length),right[1])]
            mask = intersection(mask,windows)
            if end_bands:
                lower = intersection(lower,windows[:1])
                upper = intersection(upper,windows[1:])
        base = tuple(add(t,dot(row[1:],cell)) for t,row in zip(shift,frame))
        if end_bands:
            base_walls = ((0,1,1),(2,-1,0))
            lower = clip_world(lower,frame,base,base_walls+((1,-1,0),(1,1,1),(2,1,1)),
                               station_range)
            upper = clip_world(upper,frame,base,base_walls+((1,-1,-5),(1,1,6),(0,-1,0)),
                               station_range)
            core = clip_world(mask,frame,base,base_walls+((1,-1,-1),(1,1,5),(0,-1,0),(2,1,1)),
                              station_range)
            mask = intersection([station_range],lower+core+upper)
        else:
            walls = ((0,1,1),(1,1,6),(1,-1,0),(2,1,1),(2,-1,0))
            mask = clip_world(mask,frame,base,walls,station_range)
            core = enlarge_wall(scale(-1,frame[0][0]),scale(-1,base[0]),0,station_range)
            entrance = enlarge_wall(frame[1][0],base[1],1,station_range)
            mask = intersection(mask,core+entrance)
        total += sum(hi-lo for lo,hi in mask)
    return total/mesh**2


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mesh",type=int)
    parser.add_argument("--balance-step",type=F)
    parser.add_argument("--independent-defects",action="store_true",
                        help="replay the separate-defect bound for mean slack 1/100")
    parser.add_argument("--end-bands",action="store_true",
                        help="include both wings using the ordered end-band assignments")
    args = parser.parse_args()
    mesh = args.mesh if args.mesh is not None else (47 if args.independent_defects else 32)
    step = args.balance_step if args.balance_step is not None else F(1,120 if args.independent_defects else 100)
    if mesh < 2 or step <= 0:
        parser.error("use a mesh of at least two and a positive balance step")
    if not (FX < 0 < FY and 0 < FZ and OPTIMUM == F(127565542627,37997416925)):
        raise ArithmeticError("incorrect reference rows")
    enclosures = independent_defect_enclosures if args.independent_defects else shared_defect_enclosures
    caps = [volume_cap(mesh,box,args.end_bands) for box in enclosures(step)]
    cap = max(caps,default=F(0))
    print(f"Mesh {mesh}, {len(caps)} balance intervals: "
          f"upper volume {(cap*10**6).__ceil__()}/1000000.")
    if cap >= F(15,8):
        raise ArithmeticError(f"mesh {mesh} leaves the trial volume unresolved")
