# When does one size graph determine the whole orbit?

[Mass lists](../ThreeBody/SpatialSignalSpectrum.lean#L54) · [One contact](../ThreeBody/SpaceFlyoutCoulombImpactMeasured.lean#L53) · [Whole motion](../ThreeBody/SpatialSignalIdentified.lean#L64) · [Check in Lean](#check-in-lean) · [Audit](AuditLateWeights.md)

Imagine a telescope that reports just one number over time. The number grows as the bodies spread apart. It gives more weight to heavy bodies. You see no coordinates, directions or separate distances.

Suppose one body escapes at least linearly while the other two stay within a bounded distance of each other and collide at arbitrarily late times. The collisions are isolated, and the [binary continuation](Spatial.md) specifies how the bodies move through them.

**The graph determines all three masses if you know the strength of gravity.** You can start with no estimate of the total mass. It also [determines the whole motion](OneGraph.md) up to the choice of labels and reference frame. This page explains how much can be inferred from seven local quantities at each observed collision.

These are identification results. We assume the stated behavior of one system and allow any competing Newtonian motion from distinct starting positions. The competitor can have different masses, starting positions, velocities and even a different value of gravity. No escape or symmetry assumption is made about it.

## What does the observer need?

The graph shows the moment of inertia $`I(t)=\sum_i m_i\|q_i(t)-q_{\rm cm}(t)\|^2`$ about the center of mass. All measurements here are exact.

| What agrees between two systems | What must agree |
| --- | --- |
| [Seven quantities at one sufficiently late collision](../ThreeBody/SpaceFlyoutCoulombImpactMeasured.lean#L53) of equal partners | At fixed gravity, all three masses, the mass outside the collision, the energy and the magnitude of angular momentum. The comparison can be at another date. |
| [The same seven quantities at arbitrarily late contacts](../ThreeBody/SpaceFlyoutCoulombImpactWeigh.lean#L47), for any positive masses | The masses agree up to a common factor if gravity can vary. The energy and angular momentum magnitude agree exactly. The other motion also has an escaping body and a bounded pair that collide repeatedly. |
| [Seven quantities at arbitrarily late contacts of equal partners](../ThreeBody/SpaceFlyoutCoulombImpactSeven.lean#L78), at fixed gravity | After matching labels, the relative motion agrees at every time measured from a matched contact. With synchronized clocks [the whole histories agree](../ThreeBody/SpaceFlyoutCoulombImpactSeven.lean#L86). |
| [The size graph from some time onward](../ThreeBody/SpatialSignalSpectrum.lean#L54) | All possible mass lists can be stated exactly. [One change of scale, labels and frame](OneGraph.md#what-the-theorem-says) accounts for the whole trajectory, including for unequal partners. |

“Arbitrarily late” means there is no last observation. Both observation times must become arbitrarily large together. [The matching rule](../ThreeBody/SpaceFlyoutCoulombImpactJoint.lean#L46) can require equal times, allow an offset or leave the dates unrelated. It does not require observing every collision.

## An example with no total mass supplied

Use $`G=245/968`$. Start on a line with these [exact data](../ThreeBody/SpatialEscapeExactData.lean#L30).

| Body | Mass | Position | Velocity |
| --- | ---: | ---: | ---: |
| A | 1 | 7/4 | 1 |
| B | 1 | −1/2 | −25/132 |
| C | 1 | 1/2 | 25/132 |

A recedes. B and C keep meeting. An observer who knows gravity and has the exact size graph near [one sufficiently late contact](../ThreeBody/SpaceFlyoutCoulombImpactBlindExample.lean#L66) can deduce that each mass is one, the energy is −35/176 and the angular momentum is zero. The observer need never see the launch. With gravity free, the same energy and zero angular momentum still follow.

For this example [one positive-time collision](OneGraph.md#an-observation-window-you-can-predict) is enough to determine the complete motion. The proof includes the first collision. Even a competing launch in three dimensions must reduce to this line.

## What counts as the same motion?

At known gravity the observer cannot tell which body we called A, which direction the axes point, where we placed the origin or what constant velocity we gave the whole system. We allow a reflection as well as a rotation. **One choice must work for all three bodies at all times**, including all binary collisions. The maximal time intervals must match.

If gravity can change there is one more freedom. For any positive $`s`$, multiply every length and velocity by $`s`$, divide each mass by $`s^2`$ and multiply gravity by $`s^5`$. The clock stays fixed. So do the graph, the energy and the magnitude of angular momentum.

The [necessity and converse](../ThreeBody/SpatialSignalSpectrum.lean#L54) for the masses hold for any positive masses. If the two gravity constants are $`G,G'`$, the possible lists are exactly the permutations of

```math
(rm_A,rm_B,rm_C),\; r>0,\; (G')^2 r^5=G^2.
```

Every such list occurs in a physical solution with that same graph and lifetime. The [orbit comparison](../ThreeBody/SpatialSignalStart.lean#L25) scales the competing motion back to the first system, so its length factor in that direction is $`\sqrt r`$.

## The seven quantities

Write $`\tau`$ for a binary collision time, $`u=t-\tau`$, $`S=I''(t)/2`$ away from that contact, and $`I_0=I(\tau)`$. The first two entries are $`I_0`$ and $`D=I'(\tau)/2`$. The second derivative diverges. Five finite limits describing the divergence give the remaining entries.

The first two limits are [the ones used for two different colliding pairs](ImpactRecord.md#why-contact-is-informative).

```math
\begin{aligned}\eta&=\lim_{u\to0}u^2S^3,\\ \beta&=\lim_{u\to0}\frac{(u^2S^3-\eta)S}{3\eta}.\end{aligned}
```

Set $`X=S-\beta`$ and $`C=(u^2X^3/\eta-1)X^2`$. Then take

```math
\begin{aligned}\delta&=\lim_{u\to0} C,\\ \gamma&=\lim_{u\to0}\frac{C-\delta}{3uX},\\ \sigma&=\lim_{u\to0}(C-\delta-3\gamma uX)X.\end{aligned}
```

Lean checks [the last limit in physical time](../ThreeBody/SpaceFlyoutCoulombImpactRefined.lean#L61) and [uniqueness of the seven entries](../ThreeBody/SpaceFlyoutCoulombImpactObservations.lean#L68). The limits use nearby times on the two sides of the collision. Seven ordinary samples of the graph would give different information.

## Why the last quantity matters

Let $`a`$ be the outside mass and $`b,c`$ the colliding masses. Write $`T=a+b+c`$, $`q=(b+c)/a`$, $`\mu=a(b+c)/T`$, $`\omega=GT\mu^{3/2}`$ and $`U=\omega/\sqrt{I_0}`$. Let $`h`$ be the limiting internal energy of the pair. Let $`\theta`$ be the angle between the limiting direction of the colliding edge and the line to the outside body.

[The local identities](../ThreeBody/SpaceFlyoutCoulombImpactFingerprint.lean#L41) are

```math
\begin{aligned}\eta &= \frac{2G^2(bc)^3}{9(b+c)},\\ \beta &= 2E+U-h/5,\\ \delta &= 6h^2/35,\; \gamma=-UD/I_0,\\ \sigma&=6\eta\frac{U}{I_0}\frac{3\cos^2\theta-1}{1+q}-\frac{4h^3}{75}.\end{aligned}
```

At nonzero slope, $`\gamma`$ gives $`U`$. The entry $`\delta`$ gives two possible signs for $`h`$ unless it is zero. At [sufficiently late contacts](../ThreeBody/SpaceFlyoutCoulombImpactExtreme.lean#L86), the wrong sign forces a negative value for the squared angular momentum. The [energy balance](ImpactRecord.md#why-contact-is-informative) rules it out.

The last entry now reveals $`(3\cos^2\theta-1)/(1+q)`$. In the recurrent situation the numerator is eventually [either 2 or −1](../ThreeBody/SpaceFlyoutCoulombImpactExtreme.lean#L52). Its sign tells us which. That fixes $`q`$ when both motions have this property. The proof [forces the competing motion into the same class](../ThreeBody/SpaceFlyoutCoulombImpactJointFate.lean#L65) from unbounded matching observations, then [recovers the masses](../ThreeBody/SpaceFlyoutCoulombImpactJointSites.lean#L84).

Why can one late contact suffice for equal partners? Every candidate satisfies

```math
\frac{288\eta}{\omega^2}\le q^2(1+q).
```

Equal partners [attain equality](../ThreeBody/SpaceFlyoutCoulombImpactMassRatio.lean#L76). Their $`q`$ is the smallest possible. A larger value in another explanation of the same observation would push the numerator beyond its allowed range $`[-1,2]`$. [The single-contact proof](../ThreeBody/SpaceFlyoutCoulombImpactOneRecord.lean#L52) makes this comparison without assuming that the competing pair is equal.

For the whole motion one must also recover the relative directions of the outside position, its velocity and the collision line. With repeated observations and equal partners [the geometry fixes these up to an isometry and a swap](../ThreeBody/SpaceFlyoutCoulombImpactResolve.lean). [Uniqueness from the contact state](../ThreeBody/SpaceFlyoutCoulombImpactRigidity.lean#L45) then continues the match in both time directions. For unequal partners [an eighth local quantity](OneGraph.md#why-the-eighth-quantity-helps) distinguishes the two possible directions in the recurrent case.

At [a single collision with unequal partners](AxialContact.md), the eighth quantity can recover both the mass ratio and the missing sign. The extra conditions are essential to the argument. See the [exact limit on using one date](AxialThreshold.md) when the pair’s total mass is large.

For [known masses, gravity and energy](AnyContact.md), every collision direction works. Higher coefficients in a local time variable supply the remaining geometric information. The [optimal uniform order](SharpOrders.md) is 16. For [unknown masses](TwoOrbits.md), supplying both conserved quantities leaves at most two possibilities at order 16.

## Measurements before the first collision

The [finite derivative theorem](FiniteRecord.md) lets us compare entire size records using derivatives at launch. For recurrent escape, [one uniform finite order](../ThreeBody/SpatialSignalMeasured.lean#L54) identifies all possible mass lists, even when both gravity and the total mass are unknown. [One finite order also identifies the whole motion](../ThreeBody/SpatialImprintFull.lean#L30) for arbitrary positive masses.

Lean proves that such an order exists. It gives no small numerical order or estimate of stability under measurement errors. The theorem also assumes the behavior of the first motion. Testing an arbitrary launch for that behavior is a separate problem.

## Check in Lean

Follow the [build instructions](Verification.md). Run `lake build ThreeBody.SpatialSignalIdentified` and use `lake env lean` on a file containing

```lean
import ThreeBody.SpatialSignalIdentified

open ThreeBody.Space.Tidal.LongRange.Impact
#print Imprint
#print Matches
#print Often
#print SameStart
#print SameOrbit
#check read_twins
#check Often.weigh
#check Often.symmetric
#check Reconstruction.history
#check blind_example
#print axioms spectrum
#print axioms finite_mass_lists
#print axioms twins_at_launch
#print axioms identified_example
```

The [audit](AuditLateWeights.md) lists each checked declaration. In particular, inspect the quantifiers on observation dates and the difference between identifying masses and identifying a trajectory.
