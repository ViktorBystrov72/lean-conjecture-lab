"""Exact scalar checks for CUBE_OCCUPANCY.md. Run with python3."""
from fractions import Fraction as Q


def d(s):
    return Q(str(s))


def centers():
    # 1/sqrt(3) > .577, sqrt(2/3) > .816
    assert 3*d(.577)**2 < 1 and 3*d(.816)**2 < 2
    assert d(.8165)**2*3 > 2
    assert Q(1, 3) < (d(.38)+d(.577)/2)**2
    assert (d(.92)/2-d(.38))/d(.92) > d(.086)
    assert d(.235)*d(.816) + d(.328)*d(.577) > d(.38)
    assert d(.3919)**2 < 1-d(.92)**2
    assert d(.235)*d(.3919) + d(.328)*d(.92) > d(.38)
    assert d(.8165)/(2*(1+d(.577))) < d(.26)
    for q, delta, a in [(.24, .043, .97), (.07, .015, .9975),
                        (.025, .005, .9996)]:
        q, delta, a = map(d, (q, delta, a))
        assert 1-q*q > a*a
        assert d(1.414)-2*d(.26) > d(.88)
        assert 6*d(.88)*d(.26) < 2*(1-delta)
        for t in (q/4, d(.26)):
            assert t*(d(.235)-t+d(.88)*t*t) > delta*(Q(1, 4)-t*t)
    assert (1-d(.24)**2)/2 > d(.68)**2
    assert 1+d(.24)+2*d(.62) == d(2.48)
    assert 2*d(2.48)**2+d(.24)**2 < d(3.52)**2
    assert d(.086)+(1-d(.97)) == d(.116)
    assert d(.24)**2*(d(3.52)**2-1) < (d(.97)-d(.116))**2
    assert 2*d(.24)**2 < 1


def diagonal():
    x = d(.24)**2
    assert d(.708)**2 > Q(1, 2)
    assert (1+x)/2 < 1-x and 2*(1-x) > 1
    assert 1/(1+d(.97)) < d(.508)
    assert 2*d(.49)+d(.49)**2*x < 1
    assert d(.082)*d(.49)-d(.6)*(d(.254)-d(.208)*d(.49)) > -d(.052)

    def raw(p):
        return d(.082)-d(.052)*p**2

    def charge(m, p):
        assert 0 < m < p*d(.708)
        return (m+p*d(.708))**3/(3*p)

    assert d(.24)**2 < 8*d(.97)*d(.0075)
    assert raw(d(.24))-charge(d(.0075), d(.24)) > d(.071)
    assert d(.12)+d(.015)+(1-d(.9975))/2 < d(.137)
    assert d(.137)**2 < 8*d(.9975)*d(.0024)
    assert raw(d(.07))-charge(d(.0024), d(.07)) > d(.081)
    assert d(.12)+d(.005)+(1-d(.9996))/2 < d(.126)
    assert 2*(d(.126)+d(.025))**2 < d(.215)**2*(1-2*d(.025)**2)
    assert d(.025)*(d(.025)+d(.126)) < d(.004)*d(.9996)
    assert charge(d(.002), d(.025)) < d(.00011)
    assert d(.708)-d(.9996)/2+d(.095) < d(.304)
    assert 1+d(.025)**2 < d(1.001)**2
    assert d(1.414)**2 < 2
    assert d(1.414)-2*d(.304) > d(.79)*d(1.001)
    assert raw(d(.025))+d(.79)*d(.095)**2-d(.00011) > d(.086)
    assert d(.9996)/2-d(.095)-d(.215) > d(.189)
    assert d(.214)+d(.025)*d(.708) < d(.232)
    assert raw(d(.025))-d(1.416)*d(.232)**2 > d(.005)
    assert d(.13)*d(.9996)-d(.004)-d(.025)*d(.708) > d(.108)
    assert 2*d(.21)-d(.29)-d(.004)-d(.025)*d(.708) > d(.108)
    assert d(.189)+d(.108)+d(.413) > d(.708)
    assert Q(1, 4)-d(.413)**2 > d(.05)
    assert (d(.93)-d(.826))**2 < 1-d(.93)**2
    assert d(.5)-d(.413)/d(.93) > d(.05)
    assert d(.16)*d(.05) > d(.005)


def angle():
    p, c, diameter = Q(1, 800), d(.999999), d(5.745)
    assert c*c < 1-p*p and diameter**2 > 33
    assert 2*p*diameter < 1 and 66*p*diameter < d(1.9294)
    assert d(1.415)**2 > 2
    # Divide the volume error by the half separation parameter.
    edge = 2*d(1.415)*(Q(1, 4)+2*p*diameter)/c
    end = 2*(diameter+p)/c**2
    assert edge+end < d(12.3)
    width = (1+2*p*p*diameter/c)/c
    assert width**2*diameter**2*(width**2+diameter**2) < (34*c)**2
    assert d(1.914)+d(12.3)*p < d(1.9294)
    assert d(1.914)+d(46.3)/3100 < d(1.9294)


if __name__ == "__main__":
    centers()
    diagonal()
    angle()
    print("cube occupancy: slab, diagonal, second cube and angle bounds verified")
