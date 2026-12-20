# Why the two single masses must agree

[Result and assumptions](README.md) · [Eight-page paper](TurningPair.pdf) · [Lean statement](Tern/Answer.lean#L34)

Here is the argument behind Section 2 of the paper. The puzzle is that the picture at infinity has **lost** a whole length. Two bodies, $`o,i`$, are represented by the same point. Their distance is small compared with time, but it might at first seem possible for them to stay close forever. We first recover the missing length and direction. We then show that the masses at the *other* two vertices agree. The paper takes the last step from symmetry at infinity to symmetry at every time.

We use the [physical assumptions](README.md#exact-assumptions) throughout. Absorb the positive gravitational constant into all four masses. Write $`M=m_o+m_i`$ and $`z=q_i-q_o`$. Let $`r=|z|`$. The two outside vectors $`x,y`$ run from the center of mass of this pair to $`j,k`$. When divided by time they tend to independent vectors $`X,Y`$.

## Growth

**The turning plane forces two vectors onto one line.** At late times $`N=x\times y`$ never vanishes. If $`N'`$ were parallel to $`N`$ at any one of those times, differentiating the planar condition would put every relative velocity in the plane too. Reflection in that plane, after removing common drift, and uniqueness for the ordinary Newton equations would give a fixed plane throughout the interval.

At each time let $`A`$ be the linear map on the plane that sends $`x,y`$ to $`x',y'`$. Let $`B`$ send them to their accelerations. Define

$$
D=z'-Az,
$$

$$
P=z''-Bz-3AD.
$$

Both vectors are perpendicular to $`N`$ and $`N'`$. To see this, take any of $`v=x,y,z`$. Both $`N\cdot v`$ and $`N\cdot v''`$ vanish, since Newtonian accelerations belong to the plane. Differentiating gives

$$
N'\cdot v+N\cdot v'=0,
$$

$$
N''\cdot v+2N'\cdot v'=0,
$$

$$
N'''\cdot v+3N''\cdot v'+2N'\cdot v''=0.
$$

At one fixed time, subtract the linear combination of the $`x,y`$ equations representing $`z`$. The first two give the two orthogonalities for $`D`$. Use the second equation with the coefficients representing $`D`$ to eliminate $`N''\cdot D`$ from the third difference. This gives the claim for $`P`$. In particular $`D\times P=0`$, no matter how slowly the plane turns.

**Recovering the missing scale.** The internal forces cancel in the acceleration of the center of mass. All external distances grow linearly. Thus $`t^2 x''`$ and $`t^2 y''`$ have finite limits, $`x',y'`$ tend to $`X,Y`$, and $`tA`$ approaches the identity on the moving plane. Also $`B=O(t^{-3})`$. The force difference from the outsiders satisfies

$$
\begin{aligned}
z''&=-Mz/r^3+f,\\
|f|&\le C r/t^3.
\end{aligned}
$$

Set $`e=|z'|^2-2M/r`$. The internal force cancels in $`e'=2z'\cdot f`$. Using $`r|z'|\le r(1+e)+2M`$ and $`r=o(t)`$ gives $`|e'|\le C(1+|e|)/t^2`$. Integration bounds the energy even without a lower bound on the separation. Substitution back gives $`t^2e'\to0`$. Thus $`e=e_\infty+o(1/t)`$. A positive limit is impossible. It would give a positive lower bound on the derivative of $`z\cdot z'`$, although $`z\cdot z'=o(t)`$.

Consequently $`V=\sqrt r\,z'`$ is bounded, as is $`\lambda=r^{3/2}/t`$ by integration. Put $`Z=z/r`$ and $`D_*=\sqrt r\,D`$. The two scaled expressions are

$$
D_*=V-\lambda Z+o(1),
$$

$$
r^2P=-MZ-3\lambda D_*+o(1).
$$

Taking their cross product gives $`Z\times V\to0`$. In the radial equation this implies $`r^2r''\to-M`$. Hence $`r`$ must eventually increase without bound. A nonpositive derivative would lead to a collision in finite time, and a finite upper bound would keep the second derivative uniformly negative. Now $`e_\infty=0`$ and $`r(r')^2\to2M`$, so

$$
\frac{r^{3/2}}t\longrightarrow L=\frac32\sqrt{2M}.
$$

[Physical growth theorem](Harbor/Answer.lean#L30) · [Exact conclusions](Harbor/Arrival.lean)

## Expansion

**Direction.** The scaled cross product alone does not bound the accumulated turning of the pair. Keeping the next term does. Integrating $`(tx'-x)'=tx''`$ and its companion for $`y`$ gives $`tA-\mathrm{Id}=O(\log t/t)`$ on the moving plane. In the preceding two expressions the force remainders are now $`O(1/t)`$. The same cross product therefore gives $`Z\times V=O(\log t/t)`$. The actual moment $`J=z\times z'=\sqrt r\,(Z\times V)`$ tends to zero.

Since $`J'=z\times f=O(t^{-5/3})`$, integration from infinity gives $`J=O(t^{-2/3})`$ and then $`Z'=O(t^{-2})`$. Thus $`Z`$ tends to a unit vector $`d`$ in the limiting plane. The next limit involves the derivative of the external field. Call that linear map $`T`$. Its contribution from an outside vector $`X`$ of mass $`m_j`$ acts on $`d`$ by

$$
\frac{m_j}{|X|^3}
\left(3\frac{X\cdot d}{|X|^2}X-d\right).
$$

Add the analogous term for $`Y`$. Integrating the torque and direction equations again gives

$$
t(Z-d)\to\tfrac32(Td-(d\cdot Td)d).
$$

[Direction and torque](Ferry/Answer.lean#L32)

**The logarithmic terms.** For a group center $`Q`$ with limiting velocity $`u`$ let $`F`$ be its acceleration in the diagram of the three distinct velocities, using the combined mass at the double vertex. The two types of expansion begin with

$$
Q=tu-F\log t+C+o(1),
$$

$$
\frac{r^{3/2}}L=t-\frac9{10}(d\cdot Td)\log t+C'+o(1).
$$

The constants describe genuine possible offsets. For the pair, $`z'`$ has leading radial component $`2r/(3t)`$ and the radial force correction is asymptotic to $`r(d\cdot Td)/t^3`$ in the sense of an additive $`o(r/t^3)`$ error. Integrating $`e'`$ from infinity first gives $`e=-\tfrac45 L^{4/3}(d\cdot Td)t^{-5/3}+o(t^{-5/3})`$. Substitution in the radial speed gives the displayed logarithmic coefficient. To obtain the constant term one must also bound the integrated remainder. The [energy estimate](Skiff/Energy.lean) and [offset calculation](Skiff/Offsets.lean) do this.

Put $`s=t^{1/3}`$ and $`\xi=s^{-3}\log s`$. For the scaled quantities the equations give expansions to every **finite** order in $`s^{-1}`$, with a polynomial in $`\log s`$ at each order. This works by expanding the smooth external force on separated groups and integrating its terms, then using the improved estimates in the next step. Each logarithm costs at least three inverse powers of $`s`$. Collecting the terms $`s^{-n}\xi^\ell`$ at fixed $`n`$ gives row $`n`$ in the paper. The argument compares coefficients. It never evaluates an infinite asymptotic series at physical time.

[Expansion theorem](Skiff/Answer.lean#L58) · [Integration](Brine/Track.lean) · [Induction](Skiff/Study.lean)

## Compatibility

**Why a scalene limiting triangle is impossible.** Use axes $`d,w`$ in its plane. The leading logarithms stretch the two outside columns by one linear map, of the form $`I+\xi C`$. The cross product constraint above, now at order $`\log t/t`$, shows that $`Cd`$ is parallel to $`d`$. This uses the improved moment estimate, which makes the transverse contribution at that order zero. In these axes write the stretched columns as

$$
P_\ell=A_\ell(1+J\xi)+v B_\ell\xi,
$$

$$
Q_\ell=B_\ell(1+U\xi).
$$

Here $`(A_\ell,B_\ell)`$ are the coordinates of $`X,Y`$ for $`\ell=j,k`$. We now use $`J,U`$ for the rates in the paper. Normalize each squared length $`P_\ell^2+Q_\ell^2`$ by its value at zero. If the column changes direction, its normalized quadratic has two nonreal roots. One gets a strong constraint by examining the forces algebraically at such a root.

For the transverse tide, the term from one column is

$$
\frac{3m_\ell P_\ell Q_\ell}
{(P_\ell^2+Q_\ell^2)^{5/2}}.
$$

In contrast, the relative accelerations of group centers have only third powers of lengths in their denominators. Inverting the stretched frame introduces possible poles only at real values of $`\xi`$. Why must the fifth powers cancel? Write the physical plane as a graph over the limiting plane. Differentiating this relation and using the fact that the accelerations lie in the physical plane gives [three constraints](Jetty/Relations.lean) on two unknown responses, one for the direction of the pair and one for the slope of the plane.

At a nonreal root count poles in powers of the vanishing length $`D`$, the square root of the normalized quadratic. Applying $`-\xi\,d/d\xi`$ to a pole raises its order by two, since the root is simple and nonzero. In the [eliminated equation](Jetty/Eliminate.lean), an uncanceled term of order five in the tide gives a pole of order seven for the plane response. The other response then has order at most seven. Yet the derivative of the plane response would have order nine, and its equation has only terms of order at most seven on the right. This is a contradiction. The [pole proof](Jetty/Pole.lean) works by clearing denominators and reducing at the quadratic. It does not assume convergence at a complex time.

So if one column turns, the other must have the same normalized quadratic. A nonreal root and its conjugate determine it, since the constant term is one. Cancellation of the two numerators then forces $`v=0`$. Indeed, subtracting $`J`$ times their constant coefficient from the linear one leaves $`v`$ times a strictly positive sum of weighted squares. The normalized directions agree up to reversing exactly one coordinate, and

$$
m_j/|X|^3=m_k/|Y|^3.
$$

Let $`R=|X|`$, $`S=|Y|`$ and $`D_0=|X-Y|`$. The two diagonal entries of $`C`$ in the basis $`X,Y`$ agree by this symmetry. Substitution of the last mass ratio into the Newton equations gives

$$
(S^3-R^3)(M D_0^3+m_j S^3)=0.
$$

The second factor is positive, so the two legs and the two masses agree. If neither column turns, the off-diagonal force coefficients vanish in this basis. They are positive mass multiples of the differences of inverse cubes of lengths. All three sides then agree and we need a separate argument for the masses.

[Cancellation](Jetty/Match.lean) · [Triangle reconstruction](Stern/Diagram.lean#L53) · [Physical conclusion](Dune/Answer.lean#L52)

## Equilateral case

**A scalar stretch hides the individual masses.** In this case the two stretch rates coincide. The logarithmic factor for $`r^{3/2}`$ is $`1+h\xi`$, with $`h=-27(d\cdot Td)/10`$. Write $`\tau=w\cdot Td`$. The [first comparison](Reed/Response.lean#L25) gives

$$
3(h-J)\tau=0.
$$

The common stretch rate is $`J=3(M+m_j+m_k)/R^3`$, while $`h\le27(m_j+m_k)/(10R^3)`$. Thus $`\tau=0`$. This proves $`Z=d+o(1/t)`$ and gives the first equation below. In the nonequilateral case the reflection of the two limiting columns with equal weights already gives this vanishing.

To distinguish the masses, compare the coefficients two rows later. In row two the transverse tide and the transverse acceleration of the centers have the same dependence on $`\xi`$ in the equilateral case. The constant coefficient of the latter must be three sevenths of that of the former. Substituting in the linear coefficient of the plane constraint forces the constant tide coefficient times $`h-J`$ to vanish. Expanding the force and using the first equation gives the second one.

$$
\sum_{\ell=j,k}m_\ell A_\ell B_\ell=0,
$$

$$
\sum_{\ell=j,k}m_\ell A_\ell^3 B_\ell=0.
$$

No coordinate can vanish. The first equation would put both columns on coordinate axes, contrary to their angle of 60 degrees. Thus the equations imply $`A_j^2=A_k^2`$. The lengths agree, so the other squared coordinates agree too. The columns are independent, hence exactly one sign is reversed. Substitution into the first equation gives $`m_j=m_k`$.

**One last mass condition.** Suppose it is the coordinate along $`d`$ that reverses. In either triangle shape the row-one response vanishes because the pair's mass-weighted linear displacements cancel in the center force. If $`m_o\ne m_i`$, the resulting tidal identity would require $`4P_j^2=Q_j^2`$ as polynomials. This forces equal stretch rates and thus an equilateral triangle. But then the squared base would be $`4A_j^2`$ and the squared leg $`5A_j^2`$. This rules out unequal masses within the pair in the reflection case.

[Vanishing transverse term](Reed/Answer.lean#L79) · [Equal masses and the two alternatives](Cove/Answer.lean#L61)

## From the limit to every time

The inputs to [Section 2 of the paper](TurningPair.pdf#page=2) now follow. The remaining difficulty is that a constant displacement disappears when we divide by time. The paper compares the next coefficients to [eliminate the displacement in the plane](Tern/Stage.lean#L37) and [perpendicular to it](Tern/Convergence.lean#L55). The symmetry preserves the internal separation of the pair exactly. This makes the [final force bound](Tern/Estimates.lean#L75) small enough to [force equality on a late ray](Tern/Decay.lean#L65). Ordinary uniqueness [propagates it back](Tern/Return.lean#L30) over the entire interval. The [axis corollary](ProbeEndpoint.lean#L41) identifies the symmetry axis or reflection normal with the limiting pair direction.
