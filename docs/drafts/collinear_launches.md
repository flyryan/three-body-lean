# Starting on a line

[Subject index](README.md#earlier-lineups-and-exact-decisions) · [Reader’s guide](../ResearchMap.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [J · Counting launches at nonnegative energy](all_collapses.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)
* [S · Isolating possible launches](launch_atlas.md)

</details>

We use $`r=\sqrt I`$, $`x=\log r`$, and the outgoing variables $`v>0`$, $`k=hr`$, $`d=v^2/2-k`$ of (S1). The prescribed physical velocities are obtained by reversing the ejection. Here $`h\ge0`$ is the physical energy, the three masses and $`G`$ are positive, and the placement is ordinary, so no pair starts together.

**Theorem T.** At any collinear placement there are finitely many centered collapse velocities **entirely on the line**, at every fixed nonnegative energy. Exactly one avoids every binary. Additional ones on the line can involve several binaries. At zero energy a scalar sequence of successive turns gives the exact count. At this energy, fixing a plane through the line, every collapsing velocity that leaves the line is isolated among collapse velocities. The only possible accumulation points are among the finitely many purely collinear velocities.

**Theorem T.1.** Fix the masses, $`G`$, the energy $`h\ge0`$ and the size $`r_0`$. In each compact set of noncollinear shapes, only **finitely many shapes** can have an infinite set of collapse velocities. For the other shapes of the compact set the finite counts are uniformly bounded. At $`h=0`$ there are no exceptions by Theorem J. At $`h>0`$ the statement bounds the exceptional set without proving it is nonempty.

The first theorem counts signed velocities within a fixed plane. At a line placement in three-space, zero spin implies that the two transverse components of the centered Jacobi columns of velocity are proportional as spatial vectors. Indeed the velocity in the occupied column direction has no component perpendicular to the line. Each orbit leaving the line therefore lies in one plane through it. Rotation about the line produces the other members of the spatial family. An assertion of isolated or countably many planar answers at a collinear placement must be interpreted with this freedom in mind. For noncollinear placements the plane is fixed.

## Ordered ejections on a line

In a collinear motion a binary encounter returns the adjacent bodies to the same ordering, by the quadratic leading term of the regularized relative position. Use the angle $`\theta`$ on the unit circle in the two-dimensional centered mass space of the line. Each ordering is an open interval between binary ends. Its potential $`V(\theta)`$ is strictly convex, since each term is a positive multiple of the reciprocal of a positive cosine there. Its unique minimum is at the Euler point $`\theta_*`$. Put $`U=V(\theta_*)`$. On all collinear ejections in this ordering the collision limit is Euler. In particular $`d\to U`$ on approach to zero. This also follows from the central-configuration limit for triple collision. With $`w=d\theta/d\tau`$ the equations are

```math
 \theta_x=w/v,\quad w_x=V_\theta/v-w/2,\quad
 k_x=k,\quad v=\sqrt{2(V+k)-w^2},\quad d_x=w^2/2 .              \tag{T1}
```

Consequently $`d\ge U`$ throughout, also across binaries by continuity.

No first binary is possible with $`d`$ arbitrarily close to $`U`$. For example, on each side of $`\theta_*`$ choose a closed subinterval of positive length on which $`V>U+1`$. Any passage from Euler to that binary either exceeds $`U+1/2`$ in $`d`$ or costs at least the length divided by $`2\sqrt2`$ in $`\sqrt d`$, by (S1). This gives a fixed positive margin.

Near the Euler shape and $`k=0`$ the scalar version of (S9) gives an analytic graph $`w=w(\theta,k)`$ of motions tending to Euler in the past. Here the linearized shape equation has one positive and one negative characteristic root, because $`V''(\theta_*)>0`$. Every motion converging there lies on this graph on an early tail, by variation of constants. On the right branch $`w>0`$ initially and stays positive up to its first binary, since the vector field at a zero of $`w`$ points strictly to the right. The other side has the reflected argument with its own potential. No symmetry of the masses is used. In particular any arc before its first binary ending in the small angular chart with small $`k`$ has stayed there, by monotonicity and the same local bounds. For the velocity bound in this assertion use $`w^2\le2(V-U)`$.

We show there is exactly one such arc at **any** specified radius and ordered endpoint with no earlier binary, and the angular endpoint derivative in the outgoing Euler family is nonzero. The central solution is the Euler homothety. A positive variation away from it starts with both angular displacement and angular velocity positive. The linearized equations

```math
           z_x=p/v,\qquad p_x=V''(\theta_*)z/v-p/2
```

preserve these signs at all finite radii. For a noncentral endpoint orient $`\ell=|\theta-\theta_*|`$ increasingly on its side. Before the binary, with $`u=|w|`$ and $`V`$ now a function of $`\ell`$, the equations become

```math
 \frac{dd}{d\ell}=\sqrt{(V-d)(d+k)},\qquad
 \frac{dk}{d\ell}= k\sqrt{\frac{d+k}{V-d}} .                       \tag{T2}
```

They have positive off-diagonal partial derivatives for $`k>0`$, $`d<V`$. This gives strict ordering of solutions whose data in both components start strictly ordered, and the same positivity for their differential. For instance positive entries persist by the integrating factors for the two diagonal terms.

At a small fixed $`\ell>0`$ the graph has $`u=A(k)\ell+O(\ell^2)`$ with $`A(0)>0`$. With $`v_*(k)=\sqrt{2(U+k)}`$, substitution in (T1) gives

```math
 k A'(k)=(V''(\theta_*)-A(k)^2)/v_*(k)-A(k)/2 .
```

In particular

```math
   (3/2+2A(0)/v_*(0))A'(0)=-A(0)/(2v_*(0)^2)<0 .
```

Thus $`d_k=-u u_k>0`$ for small positive $`\ell`$ and small $`k`$, uniformly. This supplies the ordered entrance data for (T2).

For $`h>0`$ fix $`k_{\rm end}=h r_0`$ and $`\ell_{\rm end}>0`$ strictly short of the binary. Start at $`\ell=\epsilon`$ on the graph with $`k`$ ranging from zero to a fixed small $`k_1<k_{\rm end}`$. For $`k=0`$ the outgoing branch reaches $`\ell_{\rm end}`$ in finite log radius from this section, by (T1) and the strict sign of the angular force. For initial $`k=k_1`$ it stays arbitrarily close to Euler up to $`k_{\rm end}`$ as $`\epsilon\downarrow0`$, by finite-time dependence. Stop at the first of the two boundaries $`k=k_{\rm end}`$ and $`\ell=\ell_{\rm end}`$. Strictly positive rates at the respective hits and continuity give a simultaneous hit for some starting $`k`$. It is unique with positive derivative of the arrival $`k`$ with respect to the entrance $`k`$, by (T2). This argument applies on every sufficiently early section of any two proposed arcs. Since the endpoint angular rate is positive, the implicit derivative of terminal angle at fixed $`k_{\rm end}`$ is nonzero. Varying the entrance $`k`$ at fixed small $`\ell`$ is a valid coordinate for the outgoing family on a nearby fixed-radius section, by transversality. For $`h=0`$ the angular equations are autonomous in $`x`$, and the translation in $`x`$ is the only choice on the branch. Its derivative at the prescribed angle is nonzero. This proves the no-binary assertion, including existence.

For finiteness, at a fixed placement and energy parameterize the possible collinear velocities by $`w`$ on the interval $`w^2\le2(V-U)`$, a compact subset of the open domain of the positive radial square root. The actual set is closed, since a noncollapsing velocity gives $`\dot I>0`$ somewhere on a finite incoming prefix. At every solution choose a late ordinary point on the incoming orbit with $`d`$ below the first-binary margin, near Euler with small $`k`$. For all neighboring solutions the remaining segment contains no binary, and the graph test above is therefore exact there. Transporting to this point across earlier binaries is analytic, as in Theorem J. Thus the set is locally analytic in an open interval at each member. It cannot have an accumulation point, since analytic continuation would extend a whole interval of solutions past any finite endpoint. The same proof gives uniform local bounds on the number at nearby ordinary ordered placements by keeping a nonzero finite-order derivative on each of finitely many charts.

## At zero energy, including the motions that leave the line

At $`h=0`$ each side of Euler gives one collinear angular motion up to translation of $`x`$. Follow it through its first binary, then through the inward turn and back to the binary, repeatedly. The motion cannot cross Euler since $`d>U`$. To justify the description, on each monotone leg

```math
            |dv/d\theta|=|w|/2\le\sqrt{V/2}
```

is integrable up to the binary. A binary is reached in finite $`\tau`$ on an increasing leg, since $`v`$ is bounded, $`|w|\to\infty`$ there and there is no ordinary stopping point. A decreasing leg has to turn since $`V`$ falls below the already attained $`d`$ near Euler, and it cannot stall asymptotically at a noncentral angle. At its turn $`V=d`$, with $`V_\ell>0`$, so the turn is simple. Finite accumulations of binaries in ordinary positive radius are excluded by regularization. The turning distances $`\ell_j`$ from Euler increase strictly towards the binary. Indeed if they stayed bounded away from the binary, the increase in $`\sqrt d`$ across a fixed interval nearer the binary on each passage would be bounded below by a positive constant by (S1), contradicting bounded $`d`$ at the turns.

Hence at $`0<\ell<\ell_{\rm binary}`$ the number of purely collinear velocities is

```math
              1+2\#\{j:\ell_j<\ell\}+\#\{j:\ell_j=\ell\}.       \tag{T3}
```

At $`\ell=0`$ only the homothety is possible. Different visits have different $`d`$ by strict increase, and similarity places each at the prescribed radius.

For the remaining assertion of Theorem T work at this same collinear placement in a fixed plane. Away from the wholly collinear velocities the collapse set is locally analytic by the direct-tail charts of Theorem J. To see this even at a line placement, follow the noncollinear motion to an ordinary noncollinear point near total collision. All required strict inequalities and graph tests hold there, and the initial placement is ordinary. If a velocity leaving the line were nonisolated, curve selection as in Theorem J and (J1) would give a circle arc with constant dilation $`D`$. In the two angular velocity coordinates at the line, the condition is a circle centered at zero. The open semicircle on which the transverse velocity has the given strict sign must then lie in the fiber by analytic continuation. By compactness both endpoints of the semicircle are collapsing, wholly collinear, with the **same** $`d`$ and opposite nonzero angular velocities. This contradicts (T3) and its distinctness argument. This proves Theorem T. $`\square`$

## Analytic rank across an endpoint binary

Consider a connected open patch of parameters specifying ordinary expanding data with $`v>0`$ and fixed $`h\ge0`$ at some positive radius. The data depend analytically on the parameters. Read the shape at a larger fixed radius $`r_0`$. Every state gets there in finite physical time, since $`\dot I`$ is positive and increasing. Locally use a regularized clock $`s`$ and write $`R(s,p)=r(s,p)-r_0`$ for parameters $`p`$. The shape, including its orientation, and $`R`$ are analytic. Its zero is simple at an ordinary endpoint. At an endpoint binary it is cubic, by (2) of the global flow and the nonzero continuous radial speed. There is exactly one real root near the endpoint for real nearby parameters. The root depends continuously on parameters by strict monotonicity. The clock and starting lift may be chosen locally.

Here is the continuation observation needed when $`R_s=0`$. Let $`H(s,p)`$ be another real analytic scalar. The condition that $`H`$ vanish at the selected root on an open parameter set extends as an identity through a neighborhood of a limiting parameter. Only the cubic case needs explanation. By Weierstrass preparation, in a small complex disk in $`s`$ the zeros of $`R`$ are the roots of a monic cubic with analytic coefficients. Divide $`H`$ by the cubic, keeping the quadratic or lower remainder. On a dense open subset of a connected small real parameter ball the degree of their greatest common divisor is constant. Indeed it is the nullity of multiplication by this remainder on the three-dimensional algebra modulo the cubic, and maximal rank is given by a nonvanishing analytic minor. A cubic with only one distinct real root either has a simple real root and a conjugate pair or has a triple root. If there is any simple real root in the ball, these simple-root parameters are open dense by the discriminant. There the common divisor has odd degree exactly when the selected real root is common. Thus an open identity forces odd degree on the generic set and the identity everywhere by continuity. If the cubic has a triple root throughout, the root is given by its quadratic coefficient divided by $`-3`$ and is analytic. This proves the observation. The argument also applies to an analytic scalar whose **zero condition** has the same meaning on overlapping clock charts.

Take as parameters $`p`$ the two disk coordinates in a small connected neighborhood of one equilateral pole at a fixed early radius, with direct ejection data from (S9). Let $`S(s,p)`$ be the oriented shape viewed in the unit sphere. Use

```math
 D_i=R_s S_{p_i}-R_{p_i}S_s,\qquad H=S\cdot(D_1\times D_2).
```

At ordinary endpoints $`H=0`$ exactly when the parameter-to-shape map has rank below two. At a binary it vanishes automatically. The zero condition is independent of the local clock. At the central homothety the map has rank two. In fact on a neighborhood of this arc it has the analytic inverse obtained by taking direct data at $`r_0`$ and flowing back to the initial radius, by Theorems A and E. Therefore the rank cannot be deficient throughout any open set of ordinary endpoints, by the continuation observation and connectedness. The same observation for the one-dimensional collinear Euler graph at a fixed early radius shows that its terminal angle cannot be constant on any open interval of ordinary endpoints. At Euler the derivative is positive as proved above. For that application one can use a scalar squared chordal distance to the proposed constant shape as $`H`$.

## A finite set of possible exceptions

Restrict the initial pole patch to a smaller compact disk. On a compact set of ordinary terminal shapes the relevant portion is covered by finitely many closed boxes with the terminal map analytic on a neighborhood of each. Each graph is definable by restricted analytic functions. On each box the rank-deficient set has dimension at most one, by the nonidentity just proved. Consequently there are only finitely many terminal shapes with an infinite fiber there. Here are details using [cell decomposition and restricted analyticity, Theorem 2.4.8 and Corollary 3.6.19](https://webusers.imj-prg.fr/~antoine.chambert-loir/enseignement/2024-25/omin/omin.pdf#page=48). Decompose the incidence graph over the two **terminal** coordinates first. A cell with positive-dimensional fibers has zero-dimensional base, since it lies over the critical graph, of dimension at most one. Equivalently perform this decomposition on the critical graph alone. A cell with finite fibers contributes at most one point per terminal parameter. The regular graph has only discrete fibers, hence only cells of this latter kind. This proves finiteness of the exceptional set and uniform boundedness of the other counts. It also bounds the number of isolated points uniformly even in exceptional fibers.

On a compact set of noncollinear terminal shapes every collapsing state can be treated using one sufficiently early radius. Indeed the set of these states is compact by Theorem J. Locally transport to an ordinary section in a small direct-tail chart. Every neighboring collapsing state matches the direct graph there, by (S3). On this chart the early shapes stay uniformly near the corresponding pole and tend to it uniformly, by the contraction on the half-line, after restriction to compactly contained parameter sets. For example the iterates in (S9) converge uniformly and each finite iterate decays uniformly at the early end. Take a finite subcover and an early radius common to all. Reflect one initial hemisphere to the other and allow both signs of the final area. Aligning a rank-two configuration is unique on the plane. Thus the bounded-patch conclusion proves Theorem T.1. $`\square`$

One local version will be useful at a collinear shape. Restrict the ejections from the Lagrange pole to a first crossing of a fixed small surrounding curve at radii bounded away from zero. The corresponding data on a sufficiently small common radius are again in a compact pole patch. Near any fixed ordinary collinear terminal shape, the preceding finite exception argument applies to this restricted family as well. After shrinking the terminal neighborhood, every **noncollinear** shape in it has a uniformly bounded number of such ejections. This does not constrain trajectories that leave the pole at arbitrarily small radii.
