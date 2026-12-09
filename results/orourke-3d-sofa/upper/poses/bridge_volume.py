"""Combine the mandatory-pose tail with fibers trapped in individual wings."""
from fractions import Fraction as F
from math import isqrt
from overlap import S, angular_data, tail_steps, up

T = F(53,20)
MU = F(7,9)
DEEP = F(17,500)

def trapped_bound(steps, mu=MU, deep=DEEP):
    # A lower bound on the mass on fibers confined to a single height-one wing.
    # Each such fiber carries at most 1/mu volume per transverse unit area.
    cap = up((1-mu*deep).numerator*S, (1-mu*deep).denominator)
    return F(sum(width*(min(original,cap) if u*mu >= S else original)
                 for u,width,original in steps), S*S)



def root(q, upper):
    """Square-root enclosure at the orientation scale."""
    a = isqrt(q.numerator*S*S//q.denominator)
    return F(a + int(upper),S)


def cap_radius(q):
    """Upper bound for the norm of the centroid at area fraction q."""
    if q > F(1,2):
        return (1-q)/q*cap_radius(1-q)
    return max((1-q)/2,F(707107,1000000)-F(2,3)*root(q,False))


def cdf_numerator(z, a, b):
    """Scaled CDF of two centered uniform summands, with doubled cutoff z."""
    def square(y):
        return max(0,y)**2
    return square(z+a+b)-square(z+a-b)-square(z-a+b)+square(z-a-b)


def offset_bound(events, steps):
    maxima = [(max(k[0] for k in boxes),max(k[1] for k in boxes))
              for _,_,boxes in events]
    result = 0
    for a,b,cl,sl,ch,sh in events[-1][-1]:
        c = max(a,b)
        grad = up(141422*c,S)
        lo_a,hi_a = 2*cl,up(grad*ch,S)
        lo_b,hi_b = 2*sl,up(grad*sh,S)
        width_a,width_b = (lo_a+hi_a)//2,max(1,(lo_b+hi_b)//2)
        err = up(hi_a-lo_a+hi_b-lo_b+4,4)
        ranked = sorted((c+min(c,bb),aa+bb) for aa,bb in maxima)
        cut = 0
        common = 10*S
        total = 0
        for u,weight,cap in steps:
            while cut < len(ranked) and ranked[cut][0] <= u:
                common = min(common,ranked[cut][1])
                cut += 1
            if u >= 2*c:
                cap = 0
            elif cut:
                left,right = u-c-err,c+common-u+err
                if left >= right:
                    cap = 0
                else:
                    displacement = max(2*260000,left+right)
                    mass = (cdf_numerator(2*right-displacement,width_a,width_b)
                            - cdf_numerator(2*left-displacement,width_a,width_b))
                    cap = min(cap,up(S*mass,8*width_a*width_b))
            total += weight*cap
        result = max(result,total)
    return F(result,S*S)


def centroid_excludes(mu0, mu1, eta0, eta1, r0, r1):
    # mu0,mu1 bound mu, eta0,eta1 bound sqrt(1-mu^2), r0,r1 bound
    # the smaller horizontal component divided by the larger one.
    x_min = eta0/root(1+r1*r1,True)
    z_min = eta0*r0/root(1+r0*r0,True)
    amin = max(F(107,1000),T-1/x_min)
    cmin = max(F(107,1000),T-1/z_min) if z_min else F(107,1000)
    if max(amin,cmin)*mu0>1:
        return True
    c = F(29,20)
    lhs = 4+mu0*(amin+cmin)-mu1*(F(13,5)+c)
    variance = eta1**2+mu1**2*(c*c-1)+2*mu1*eta1*F(23,100)
    radii = cap_radius(mu0*amin)**2+cap_radius(mu0*cmin)**2
    return lhs>0 and lhs*lhs > 2*radii*variance


def square_band(h):
    if h <= 0:
        return 0
    if h >= S:
        return S
    if 2*h*h<=S*S:
        return up(2*141422*h-h*h,2*S)
    return up(S*S+h*h,2*S)


def strip_bound(mu0,eta0,r,steps):
    p=r/(1+r*r)
    coeff=2*eta0*p
    slope=(coeff*S).__floor__()
    intercept=((root(1+2*p,True)+coeff/mu0)*S).__ceil__()
    total=0
    for u,weight,cap in steps:
        if u*mu0>2*S:
            cap=min(cap,square_band(intercept-(u*slope//S)))
        total+=weight*cap
    return F(total,S*S)


def tilt_exclusion(steps, grid=400):
    # No box with 7/9 <= mu <= 7/8 is consistent with both bounds.
    worst=F(0)
    checked=0
    for i in range((MU*grid).__floor__(),(F(7,8)*grid).__ceil__()):
        lo=max(MU,F(i,grid))
        hi=min(F(7,8),F(i+1,grid))
        e_lo=root(1-hi*hi,False)
        e_hi=root(1-lo*lo,True)
        for j in range(grid):
            checked+=1
            r0,r1=F(j,grid),F(j+1,grid)
            if centroid_excludes(lo,hi,e_lo,e_hi,r0,r1):
                continue
            result=strip_bound(lo,e_lo,r0,steps)
            if result>=T:
                print("Unresolved",lo,hi,r0,r1,result,flush=True)
                raise ArithmeticError("unexcluded bridge tilt")
            worst=max(worst,result)
            # The strip bound decreases as r increases on this domain.
            break
    return checked,worst


if __name__ == "__main__":
    events = angular_data(int(T*S),roll_den=256,pitch_den=512,include_diagonal=True)
    steps = list(tail_steps(events))
    result = trapped_bound(steps)
    print("Upper bound if deep-wing mass is at least 17/500:",result)
    assert result < T
    offset = offset_bound(events,steps)
    print("Upper bound for diagonal offset at least 13/5:",offset)
    assert offset < T
    print("Centroid boxes and maximum conditional strip bound:",tilt_exclusion(steps))
