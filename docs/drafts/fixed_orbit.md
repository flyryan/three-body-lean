# Sampling one bounded orbit at fixed times

[Subject index](README.md#escape-and-long-term-predictions) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AI · Escape, bounded motion and repeated returns](final_motions.md)

</details>

Consider a single fixed three-body motion. The input to a prediction is just a positive integer $`k`$ written in binary. Measure the absolute height of the axial body above the plane of the other two at physical time $`kW`$ for a fixed integer $`W>0`$. The plane here is through the base center perpendicular to the fixed spin. The test asks if that height exceeds a fixed threshold $`Q`$. Require a gap of at least 1 from the threshold for **every** $`k`$. It suffices to read one Cartesian component of one body, since the center is fixed and the axial coordinate of the third body is $`2z/(2+\epsilon)`$.

A real constant is polynomial-time computable when a dyadic approximation with error at most $`2^{-p}`$ can be produced in time polynomial in $`p`$. Let $`\mathsf E`$ denote the class of binary languages decidable in deterministic time $`2^{O(m)}`$ for inputs of length $`m`$. We use canonical binary positive integers, or equivalently prepend a leading one to an arbitrary string.

**Theorem AJ.** With the fixed positive masses, energy, spin and fixed rational initial placement of Theorem AI, there are integers $`W,Q`$ for which the following holds. By choosing a single polynomial-time computable real velocity parameter, the resulting height answers as a function of $`k`$ can realize **every language in $`\mathsf E`$**. All the orbits used are bounded in the future, with uniform upper and strictly positive lower bounds on every distance. Conversely every such uniformly separated threshold record for a fixed bounded orbit away from collisions with polynomial-time computable initial data is in $`\mathsf E`$.

In particular **one fixed orbit** has an $`\mathsf{EXPTIME}`$-complete height question under polynomial-time many-one reductions. Even a fixed tolerance for the positions on that orbit precludes prediction in time polynomial in the bit length of the physical time. No oracle for arbitrary real data is needed in this assertion.

This is a result about **encoding** and time complexity. Constructing the initial real will itself use the algorithm for the chosen language. We make no rationality claim for that velocity or claim of a simulation starting from a finite list of rational coordinates. The distinction from unspecified real oracles in [Vasiliev and Pavlov](https://arxiv.org/pdf/1704.08762#page=4) is essential. The choice of **fixed physical sampling times** also requires some care because the elapsed times of successive returns are variable.

## Polynomial cost of constructing a bounded itinerary

Use the central crossings and long joins of AI. Take all join integers at least $`N`$, increasing $`N`$ once if needed. In this proof the alphabet of join integers will be finite. We first check that an initial velocity can be computed to $`p`$ bits in polynomial time in $`p`$ if the first $`O(p+1)`$ symbols are supplied. In particular we do not need a polynomial-time algorithm for the infinite parabolic graphs.

Use the two ordinary central coordinates at each interior site, and the radial velocity at the fixed initial placement for the first site, pulling the latter back by the short flow to its central crossing. Let $`c_i`$ denote these states in their ordinary coordinates. Use the residual equations of (AI14) after canceling the limiting graphs from the two sides. The two residuals at an interior site are

```math
 \begin{split}
    v(c_i)-Q_{\rm ret}(\alpha(c_{i-1}),\beta(c_i)+2\pi n_{i-1}),\\
    u(c_i)-P(\alpha(c_i),\beta(c_{i+1})+2\pi n_i).
 \end{split}                                                    \tag{AJ1}
```

Here $`Q_{\rm ret}`$ denotes the returning velocity called $`Q`$ in AI. At the first site retain just the second residual. As the lower bound on the join integers tends to infinity, the rows and their first derivatives converge uniformly on local compact boxes to the independent site equations (AI13). Their center derivatives are invertible, including the scalar one at the first site.

Take fixed **rational** matrices close to the inverses of these center derivatives. Subtract the product of the corresponding matrix with the residual from each proposed site. By continuity at the limiting zeros one can choose small rational boxes containing these zeros in their interiors and then $`N`$ so that this iteration maps the boxes strictly inside themselves and has row sum norm at most $`\lambda<1/2`$ in maximum norm. Indeed the diagonal derivative of the iteration at each limiting zero can be made arbitrarily small by the rational choice, the neighbor derivatives tend to zero, and the errors at the zeros tend to zero. Choose boxes with centers close enough to the zeros relative to their radii. Only two types of site are needed. These choices work for all subsequent finite alphabets above $`N`$.

For fixed integer arguments from such an alphabet, (AJ1), the physical time from one central crossing to the next, and the offset from the first crossing to the prescribed initial placement are polynomial-time computable to $`p`$ bits on these boxes. Here is a direct justification.

* Each passage belongs to a compact family of **finite** nonsingular arcs. Maximum height, duration and the reciprocal of the crossing speed are bounded by constants for this alphabet by (AI10), the endpoint graphs and the ordinary section bounds. The energy equation for the action, the short inverse changes of coordinates and Kepler's equation have nonsingular derivatives on the selected neighborhoods. They use elementary analytic functions on compact ranges. For instance sine and cosine follow by Taylor expansion and the inverse tests by bisection with a strict lower derivative bound. Use fixed angle lifts on the boxes.
* Physical integration over such a bounded arc takes polynomial bit work. Use the polynomial lift of AA over a bounded number of short disks. If mean anomaly is needed, follow its continuous lift by short pieces, or integrate (AI5) with its analytic field. For the latter the same Taylor estimate follows by adjoining sine, cosine, square roots and the implicit variables with derivatives from their equations. The inverse derivatives can be adjoined by differentiation of a reciprocal. The real ranges are compact with denominators separated, giving fixed analytic step sizes.
* For the two endpoint phases the shooting derivative in (AI12) has $`b_1`$ bounded away from zero. One may solve the equation that the final height is $`Z`$ by bisection in a regular bracket about the desired inward crossing. The inverse branch is unique by the monotonicity proof. Such brackets with strict derivative and crossing margins work on a finite cover of the compact input boxes. They can be fixed with rational endpoints, using overlapping neighborhoods in the phase arguments. This only uses finitely many integer symbols. Interior propagation and inversion need $`p+O(1)`$ bits up to fixed factors. Physical duration is obtained by integrating $`1/\Omega`$ or by the physical-time sections.

The constants in these polynomial bounds can be very large. No operation involving an unbounded wait occurs inside one row. From any fixed dyadic centers, $`O(p+1)`$ iterations suffice by contraction, allowing fresh row errors less than $`(1-\lambda)2^{-p}`$ times a small fixed factor. Use the strict image margins when rounding. Only the sites within that many edges of the requested sites enter these iterations because a row uses at most its nearest neighbors. Thus the velocity has the asserted precision cost. Similarly the time of crossing $`j`$ can be computed to absolute error $`2^{-p}`$ in polynomial time in $`j+p+1`$ given sufficiently many symbols, using an additional $`O(\log(2+j))`$ places for summation. All finite constants, boxes and rational matrices here are independent of the language that will be encoded.

## Making the readings occur at fixed times

Use two integers, the fixed $`N`$ and a larger $`K`$ to be selected. Write $`s_j`$ for the physical time of central crossing $`j`$ relative to the prescribed initial placement. Thus $`s_0`$ is a bounded negative offset. For either symbol $`a`$ the passage time is a Lipschitz function of its two central states, with a bound $`L_a`$ and upper time $`U_a`$. There is a positive common lower time. These constants can depend on the symbol. An $`N`$ passage has bounded absolute height, say less than $`Q-2`$ with $`Q`$ a fixed integer.

If two sequences agree in their first $`j`$ joins, the difference of the two states at site $`i\le j`$ is at most $`C\lambda^{j-i}`$. This follows by iterating the contraction from common centers up to the point where the different symbols can first affect the output. The constant $`C`$ depends only on the boxes and contraction, independently of $`K`$. Consequently, if the last $`d`$ of those joins are $`N`$,

```math
                    |s_j-s_j'|\le C_N+C_K\lambda^d .            \tag{AJ2}
```

Indeed the offset and the time differences in the last $`d`$ joins are bounded by their Lipschitz constants times a geometric sum. The earlier $`K`$ terms have the additional factor $`\lambda^d`$. In particular $`C_N`$ is independent of $`K`$. This bound prevents an accumulated timing error from moving a later reading to the wrong excursion.

There is a fixed age $`A`$ after a central crossing by which every sufficiently long excursion has risen beyond $`Q+2`$. To see this, the central segment to $`Z`$ is bounded in time, and (AI10) bounds the rising time to any fixed higher level once the peak exceeds twice that level. The time of descent back through that level tends uniformly to infinity with the join integer. Choose an integer $`\Delta`$ so large that

```math
          \Delta/2>A,\qquad \Delta/2>C_N+U_N+5 .
```

Now fix $`K`$ large enough that every one of its excursions is above $`Q+2`$ in absolute height at all ages in $`[\Delta/2,2\Delta]`$. Choose $`d`$ large enough that $`C_K\lambda^d\le1`$. Only after these choices select the integer sampling interval $`W`$ very large compared with $`d`$, the passage times, $`\Delta`$ and the initial offset. For instance, with $`U`$ an upper bound on $`U_N,U_K,1`$ and the absolute initial offset, one may take

```math
                       W>10\big((d+5)U+3\Delta\big).
```

For any desired sequence of bits $`b_k`$, construct the join symbols in increasing order. A decision site for bit $`k`$ will be chosen near $`kW-\Delta`$. Start with at least $`d`$ ordinary $`N`$ joins and require at least $`d`$ further $`N`$ joins after each decision site. At a candidate site $`j`$, complete the assigned prefix hypothetically by all $`N`$ and estimate $`s_j`$ of this completion within 1 by the finite calculation above. Use a fixed dyadic algorithm for this estimate. If its value is below $`kW-\Delta`$, assign $`N`$ and continue. At the first estimate at least $`kW-\Delta`$ use $`K`$ for a one and $`N`$ for a zero. Then move to the next bit.

The initial wait and each compulsory wait end strictly before the next trigger. For the initial one this follows from the choice of $`W`$. Inductively the all-$`N`$ estimate at the preceding decision differed from its trigger by at most $`U_N+2`$ as explained below. Changing its completion after that decision changes the time at the decision by at most $`C_N+1`$ by (AJ2), and the next $`d+1`$ passages cost at most $`(d+1)U`$. These bounds leave room even for the unit estimate errors. While searching for a trigger all hypothetical completions agree, since only $`N`$ is appended. The estimates must therefore pass the trigger and the first passage overshoots it by at most $`U_N+2`$. In the **actual** infinite sequence the time of the decision crossing differs from the trigger by at most $`C_N+U_N+4`$, again by (AJ2). Thus $`kW`$ is at an age in $`[\Delta/2,2\Delta]`$ after that crossing. For a one it sees the high portion of the designated $`K`$ excursion. For a zero it sees only $`N`$ passages, since the next decision occurs after the sample. This proves the demanded separation at one physical instant per bit.

## Cost and the complete example

If $`b_k`$ is decidable in time $`2^{O(m)}`$ on a binary integer of length $`m`$, then it costs at most a polynomial in the **value** $`k`$. To assign the first $`j`$ symbols the scheduling procedure makes at most $`j+1`$ such bit decisions with indices at most $`j+1`$ and at most $`j+1`$ hypothetical time calculations, each polynomial in $`j+1`$. No call to the future bits is needed to make those time estimates. In particular the first $`O(p+1)`$ symbols and then the starting velocity to $`p`$ places are computable in polynomial time in $`p`$. Constants can depend on the decider, while the dynamics, rational placement, allowed box, integers $`W,Q`$ and uniform geometric bounds are fixed.

Conversely, a bounded trajectory with all gaps bounded below stays in a compact ordinary region with bounded velocities by energy. On this region any fixed local step has bounded error amplification. A sufficiently small fixed step and $`O(k+1)`$ places suffice through time $`kW`$ at fixed tolerance, for instance by the polynomial Taylor argument in AA. The position calculation and the starting approximations thus cost a polynomial in $`k+1`$. The threshold gap resolves the answer without a real equality test. This proves the converse.

For clarity about completeness, one can take the bits to decide padded deterministic bounded acceptance. Interpret a binary string with a leading one as a delimited machine, input and ignored padding, rejecting ill-formed strings. For total string length $`m`$ accept if the machine accepts within $`2^m`$ steps. Direct universal simulation with even polynomial overhead in that bound gives time $`2^{O(m)}`$. For any language decided within $`2^{p(l)}`$ steps on length $`l`$, insert the fixed decider and pad the encoded query to length at least $`p(l)`$, still polynomial in $`l`$. This is a polynomial-time reduction. Thus the single fixed orbit for these bits has the asserted completeness. The strict separation from polynomial time uses the deterministic time hierarchy. Equivalently, diagonalize within exponential time by simulating the encoded machine on its own padded code for $`2^m`$ steps and reversing the acceptance answer. Sufficiently long padding defeats any proposed polynomial-time decider for that diagonal language. This argument concerns ordinary worst-case computation with time written in binary. $`\square`$

A further consequence is that no computable procedure, given a program promising a polynomial-time name of such a velocity, can always decide whether **any** sampled height exceeds the threshold. Take $`b_k=1`$ if a specified machine halts within $`k`$ steps. This sequence has the required uniform polynomial bound in $`k`$, and the construction is effective with the same dynamics and recording times. Exceedance at some sample is semidecidable by direct simulation and the uniform margin. This gives the ordinary halting obstruction even among bounded, collision-free examples. The assertion concerns the sampled heights, with no condition on unsampled instants.
