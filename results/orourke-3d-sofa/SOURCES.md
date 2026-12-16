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
$M\ge6$. The [direct physical argument](upper/RemoteRigidTube.lean) gives
the series for $M\ge\sqrt{33}$ in Lean, including the [diameter endpoint](upper/REMOTE_SEPARATION.md#at-the-diameter-endpoint). The [computer-assisted exclusion](upper/REMOTE_SEPARATION.md)
gives the same ordinary and relaxed volume sets as at six for $M\ge16/3$.
Earlier [chord and wall estimates](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/upper/AXIAL_CHORD.md)
gave the ordinary supremum for $M\ge5.67$.

[Problem 6.64 of Georgiev, Gómez-Serrano, Tao and Wagner](https://arxiv.org/html/2511.02864v3#S6.Thmtheorem64)
also asks about distant turns. Their [companion notebook](https://github.com/google-deepmind/alphaevolve_repository_of_problems/blob/8f447457957deac61e28bf1676746f0753b3b2f8/experiments/the_3d_moving_sofa/the_3d_moving_sofa.ipynb)
uses clear length four. The earlier [compression lemma](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/ORIENTATIONS.md#which-supremum-can-be-larger)
and the [joint section and bridge estimate](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/upper/JOINT_TURNS.md#the-upper-bound-23291000-at-exact-clear-length-four)
gave $V\le V(4)\le2.329$. The [new comparison](upper/NEARBY.md)
and [one-sided limits](upper/REMOTE_LIMITS.md) give
$V\le O(4)\le V(4)\le W(4)\le2.30$. The upper bound holds from
$M=3$ on, even for compact connected sets of poses. Whether $V(4)=V$
remains open. See the [research history](PROGRESS.md) for the
different branch tips and the [inverse theorem](upper/REMOTE_FRONTIER.md)
for the critical length at fixed normalized volume.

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
[Khy Bolt’s construction](https://doi.org/10.5281/zenodo.24747014) gives
the stronger lower bound $1.929463$ by a
[diameter estimate and lengthening](../../research/orourke-3d-sofa/attainment/BOLT_EXTENSION.md).
The [upper certificate](upper/REMOTE_EXPOSURE.md) gives $219/100$ by
comparing sections of the same material body throughout the two turns
for $M\ge6$. These numerical bounds are independent of the original
[series proof](upper/REMOTE_GRID.md). The extension to $16/3$ uses the
cube count of the rational construction and a separate integer cover.
This account gives context for the calculations and makes no claim of priority.

## Data attribution

The [rational knots](variational/double-screw-rational-knots.txt) are adapted
from [Shane Fan's double screw](https://github.com/shane-fan/sofa3d-snake-corridor/blob/ea2a23b2b136fb3e616d8fdb9507e42f916f76b8/paths/double_screw.json),
© 2026 Shane Fan, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
We resampled the motion, rounded translations and quaternions to a dyadic
grid, chose consistent signs and fixed the endpoint poses. The adapted
trajectory uses rational interpolation. The [data notice](variational/NOTICE.md)
records the source revision and checksums.
