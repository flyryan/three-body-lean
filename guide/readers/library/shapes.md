<a name="can-a-triangle-keep-its-shape-or-lose-it"></a>

# Shape evolution and free-time minimization

[Index](../INDEX.md) · [Results](../FALLS.md) · [Verification](../../CHECKING.md)

For an ejection from total collision, the shape can determine the earlier orbit. Minimization of action imposes a different condition and permits variations out of the original line.

<a name="the-first-time-three-equal-masses-line-up"></a>

## [First syzygy in the equal-mass ejection problem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FirstAlignment.md)

For three equal masses emerging from total collision at zero energy, a changing shape reaches the boundary of the shape disk in finite time. The first syzygy determines the earlier shape history on the chosen hemisphere.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/FirstAlignment.pdf) · [`spatial`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/PhysicalAlignment.lean#L47) · [`ThreeBody.PhysicalAlignment`](../../CHECKING.md#checking-one-main-theorem)

<a name="a-sharp-free-time-criterion-for-euler-ejections"></a>

## [The Euler ejection criterion](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Euler.md)

In dimension at least two the gaps and masses of an Euler configuration decide free-time minimality of the homothetic ejection at nonnegative energy. Competitors are unrestricted in space. For unit outer masses the threshold for the middle mass is 55/4.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/EulerEjections-reading.pdf) · [`Gaps.all_energies`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Clock.lean#L153) · [`ThreeBody.Clock`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-a-triangle-stay-almost-symmetric-forever"></a>

## [Uniform proximity to isosceles shapes](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AlmostSymmetric.md)

At every negative energy there exist complete collision-free motions of three equal masses with zero angular momentum, arbitrarily close to isosceles at all times and scalene at the initial instant. They escape in both directions of time. The bounded case remains open.

[Paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/NearIsosceles.pdf) · [`family`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/EscapeFamily.lean#L37) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-almost-symmetric-flyby) · [`ThreeBody.EscapeFamily`](../../CHECKING.md#checking-one-main-theorem)

<a name="a-triangle-that-lines-up-while-every-side-gets-longer"></a>

## [Alignment with all distances increasing](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/MovingLineup.md)

A triangle with initial sides 20, 51 and 37 can reach a syzygy before time one even as all three distances increase. Bounds on area and side lengths separate the two effects.

[`example_from_data`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/GrowingMotion.lean#L66) · [`ThreeBody.GrowingMotion`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-three-bodies-line-up-in-any-order"></a>

## [Prescribed words of syzygies](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LineupSequences.md)

The drafts treat both literal crossing sequences and sequences reduced by cancelling adjacent repetitions. The proposed general existence arguments await independent review.

[Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-prescribed-lineups)

<a name="repeating-orbits-when-total-angular-momentum-is-zero"></a>

## [Periodic words at zero angular momentum](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/PeriodicMotion.md)

Lean verifies cancellation across concatenated blocks. For example, the word 1 2 2 1 3 2 reduces to 3 2. Realization of every proposed word by a periodic orbit remains a separate question.

[`across`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/PassageWords.lean#L67) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#orbits-and-lineups) · [`ThreeBody.PassageWords`](../../CHECKING.md#checking-one-main-theorem)
