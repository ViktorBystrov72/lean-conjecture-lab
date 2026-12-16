"""Check the centered-square projection comparison by univariate real algebra.

Requires the z3-solver Python package. Every solver input is a Boolean
combination of inequalities between integer polynomials in one real variable.
"""
from itertools import product

from z3 import Real, RealVal, SolverFor, simplify, unsat


def main():
    r = Real("r")
    m, p = 1+r*r, 1-r*r
    knots = (p+r, p-r, 3*r, r)
    h = 2*(p*p-4*r*r)

    def polynomial(expr):
        return simplify(expr + 0*r, som=True)

    tests = 0
    for flags in product((0,1), repeat=4):
        # knots[0] >= knots[1], knots[0] >= knots[2],
        # knots[1] >= knots[3], knots[2] >= knots[3] for p >= 2r.
        if (flags[1] > flags[0] or flags[2] > flags[0] or
                flags[3] > flags[1] or flags[3] > flags[2]):
            continue
        active = [(1 if j < 2 else -1, z)
                  for j,(z,f) in enumerate(zip(knots,flags)) if f]
        # Q(u) = A*u^2 + B*u + C on this active interval.
        A = polynomial(m*m*sum(sign for sign,_ in active) - h)
        B = polynomial(-2*m*m*sum(sign*z for sign,z in active) + 2*h*m)
        C = polynomial(m*m*sum(sign*z*z for sign,z in active) - h*m*m)
        candidates = [(z,RealVal(1)) for z in (0,m,*knots)]
        candidates.append((-B,2*A))  # Interior minima need A>0.
        for n,d in candidates:
            solver = SolverFor("QF_NRA")
            solver.add(r>0, p>2*r, d>0, polynomial(n)>=0, polynomial(m*d-n)>=0)
            for z, used in zip(knots,flags):
                residual = polynomial(z*d-n)
                solver.add(residual>=0 if used else residual<=0)
            solver.add(polynomial(A*n*n + B*n*d + C*d*d)<0)
            if solver.check() != unsat:
                raise ArithmeticError("unexcluded negative value at a quadratic minimum")
            tests += 1
    print(f"All {tests} univariate counterexample systems are unsatisfiable.")


if __name__ == "__main__":
    main()
