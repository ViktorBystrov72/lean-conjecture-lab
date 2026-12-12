# Sources and conventions

## The question and the corridor

Joseph O'Rourke asked for the largest volume of an object that can pass two
right-angle turns in perpendicular planes in a corridor with a unit-square
cross-section. He asked that the turns be far enough apart for their separation
to have no effect. See the [original question on MathOverflow](https://mathoverflow.net/questions/246914)
and the 2017 CCCG proceedings, “Sofa in Snakey 3D Corridor”.

We use the following closed corridor $K_M$, with the length convention of
[Tang](https://arxiv.org/abs/2610.14051) and [Tomar](https://hexagonmath.org/2611.00477v2).

| Arm | Coordinates |
| --- | --- |
| Entry | $(-\infty,0]\times[0,1]\times[0,1]$ |
| Middle | $[0,1]\times[0,M+1]\times[0,1]$ |
| Exit | $[0,1]\times[M+1,M+2]\times[0,\infty)$ |

The clear part of the middle arm runs from $y=1$ to $y=M+1$.
The [Lean definition](../../ConjectureLab/Orourke/RemotePhysical.lean) extends
the middle box to $y=M+2$ inside the outlet, which leaves the union unchanged.

A body is a nonempty compact connected subset of $\mathbb R^3$.
Its volume is Lebesgue measure. A continuous path of rotations in $SO(3)$
and translations must keep the whole body in the corridor. At the start the
whole body is in the entry arm and at the end it is in the exit arm. The
orientations at both ends are free. A further slide in the positive $z$
direction puts the body entirely past the last corner. The
[diameter bound](upper/REMOTE_NORMALIZATION.md#a-short-diameter-argument-for-the-distant-case)
and [length change](../../ConjectureLab/Orourke/RemoteLength.lean) apply for all
$M\ge6$. The argument does not require six to be the smallest such threshold.

[Problem 6.64 of Georgiev, Gómez-Serrano, Tao and Wagner](https://arxiv.org/html/2511.02864v3#S6.Thmtheorem64)
also asks about distant turns. Their [companion notebook](https://github.com/google-deepmind/alphaevolve_repository_of_problems/blob/8f447457957deac61e28bf1676746f0753b3b2f8/experiments/the_3d_moving_sofa/the_3d_moving_sofa.ipynb)
uses clear length four. The proof of the series needs the diameter bound to
be smaller than the clear length. It gives no formula here for $M=4$.

## Bounds and their scope

- O'Rourke describes an intersection of two extrusions, with reported volume
  $4(8+\pi^3)/(3\pi^3)$. [RavenclawPrefect's answer](https://mathoverflow.net/a/432093)
  integrates a cylindrical trimming with volume about $1.76755$.
- Yuzhe Tang reports a lower bound of $1.8558404$ for $K_4$ and discusses
  the distinction between sampled points and solid cubes in Remark 2.5.
  His upper-bound paper gives an analytic estimate of $4.2862$ for $M\ge2.61$
  and a computer-assisted estimate of $3.4083$ for $M>2.2$.
  [Lower bound](https://arxiv.org/abs/2610.14051) · [Upper bound](https://arxiv.org/abs/2610.14050)
- Tejasvi Singh Tomar proves $2\sqrt2$ as an upper bound for $M>2+\sqrt2$,
  using an intermediate orientation and a bound on the intersection of
  two square tubes. [Paper](https://hexagonmath.org/2611.00477v2)
  · [Formalization](https://github.com/tejasvi/snake-sofa-bound/tree/a960ce01b740ae0d4716c99e08f0712d2974fc32)
- Shane Fan's exact depth-six certificate for the double screw gives
  $2060414523/1073741824=1.918910558\ldots$ with a free terminal frame.
  The paper also reports a finer floating-point estimate of $1.923975$.
  [Paper and data](https://zenodo.org/records/24541432)
  · [Reported values](https://github.com/shane-fan/sofa3d-snake-corridor/blob/ea2a23b2b136fb3e616d8fdb9507e42f916f76b8/README.md)
  · [Exact replay](https://github.com/shane-fan/sofa3d-snake-corridor/blob/ea2a23b2b136fb3e616d8fdb9507e42f916f76b8/results/exact/double_screw/screwAgpu_exact.json)

The [rational construction](variational/DOUBLE_SCREW.md) adapts Fan's path.
Its slab conditions allow an inserted translation for every $M\ge4$.
The [upper certificate](upper/REMOTE_EXPOSURE.md) compares sections of the
same material body throughout the two turns for $M\ge6$. Both numerical
results are independent of the [series proof](upper/REMOTE_GRID.md).
This account gives context for the calculations and makes no claim of priority.

## Data attribution

The [rational knots](variational/double-screw-rational-knots.txt) are adapted
from [Shane Fan's double screw](https://github.com/shane-fan/sofa3d-snake-corridor/blob/ea2a23b2b136fb3e616d8fdb9507e42f916f76b8/paths/double_screw.json),
© 2026 Shane Fan, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
We resampled the motion, rounded translations and quaternions to a dyadic
grid, chose consistent signs and fixed the endpoint poses. The adapted
trajectory uses rational interpolation. The [data notice](variational/NOTICE.md)
records the source revision and checksums.
