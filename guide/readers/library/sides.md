<a name="if-you-can-measure-every-side-what-else-do-you-need"></a>

# Labelled distances and congruence

[Index](../INDEX.md) · [Results](../SIZE.md) · [Verification](../../CHECKING.md)

For a release from rest, three lengths and their accelerations can determine the gravitational parameters. For fixed masses, the corresponding inverse problem for moving bodies has a sharp fifth-order bound.

<a name="weighing-three-bodies-at-the-instant-of-release"></a>

## [A linear mass inverse](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SixReadings.md)

At a noncollinear, nonequilateral release from rest, feasible lengths and length accelerations determine all three products of mass and gravity. At an equilateral release the linear system loses rank.

[`six`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialWeighSix.lean#L68) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSixReadings.md) · [`ThreeBody.SpatialWeighSix`](../../CHECKING.md#checking-one-main-theorem)

<a name="five-derivatives-determine-all-three-distance-histories"></a>

## [A sharp order for the distance histories](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SideRecord.md)

At fixed masses and gravity, the values and derivatives through order five of the three labelled distances at an ordinary instant determine their entire histories. Equilateral launches can agree through order four and then differ.

[`five`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialSideFive.lean#L37) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSideRecord.md) · [`ThreeBody.SpatialSideFive`](../../CHECKING.md#checking-one-main-theorem)

<a name="do-the-three-distances-determine-the-actual-motion"></a>

## [Reconstruction up to one inertial frame](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/SameMotion.md)

At fixed masses and gravity, equality of the labelled histories implies one isometry and a common drift throughout if the triangle is ever nonequilateral. Permanent equilateral motion can conceal the sign of rotation.

[`resolution`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialCongruenceException.lean#L22) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSameMotion.md) · [`ThreeBody.SpatialCongruenceException`](../../CHECKING.md#checking-one-main-theorem)
