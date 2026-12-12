# Almost isosceles motion with an escaping body

[Subject index](README.md#escape-and-long-term-predictions) · [Reader’s guide](../AlmostSymmetric.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

This proposed counterexample to [Question 3](https://arxiv.org/pdf/1412.2263#page=17) allows escape in both directions of time. The bounded-motion version remains separate.

[Moeckel and Montgomery, Section 3, Question 3](https://arxiv.org/pdf/1412.2263#page=17) ask whether sufficiently close proximity to the isosceles submanifold throughout a solution's existence forces the solution itself to be isosceles. Their hypotheses specify equal masses, negative energy, zero angular momentum and distance on the shape sphere. We propose a negative answer under these hypotheses. In fact we can use just **one** of the three great circles.

**Proposed theorem AY.** Given any $`\epsilon>0`$ and any negative energy, for three equal positive masses there is a nonempty relatively open set of ordinary, zero-angular-momentum initial conditions at that energy with these properties.

* The triangle at time zero is scalene and noncollinear. Its shape remains within $`\epsilon`$ of the same isosceles great circle for all real time.
* The motions are complete and collision-free, with a positive lower bound on every mutual distance. Both as $`t\to+\infty`$ and as $`t\to-\infty`$, the same third body escapes from the pair with positive limiting speed. The shape tends to the binary point of that circle at both ends of time.

Thus escape is essential to the scope of this answer. The proof leaves open the question with the additional requirement that the motion remain bounded, or that the shape remain away from the binary points.

## An elementary escaping reference

Use units with all masses and $`G`$ equal to one. Write $`x=q_2-q_1`$ and $`y=q_3-(q_1+q_2)/2`$. Keep the center fixed. The energy and angular momentum are

```math
 E=\frac{|\dot x|^2}4+\frac{|\dot y|^2}3-\frac1{|x|}
      -\frac1{|y-x/2|}-\frac1{|y+x/2|},\qquad
 J=\tfrac12 x\wedge\dot x+\tfrac23 y\wedge\dot y.
```

Take

```math
          x=(1,0),\quad \dot x=0,\quad y=0,\quad
          \dot y=(0,77/20).
```

Then $`E=-71/1200,\ J=0`$. This configuration is ordinary. The motion remains isosceles under binary regularization by symmetry. Time reversal is reflection in the initial line. In this paragraph write $`x,y`$ also for the horizontal base length and vertical signed height. Up to the first binary we have

```math
 \ddot x=-2/x^2-x/D^3,\qquad
 \ddot y=-3y/D^3,\qquad D^2=y^2+x^2/4 .
```

We claim the height reaches $`2/3`$ with $`\dot y>3`$ before the first binary. Bootstrap $`x\ge1-y^2/2`$ and $`\dot y>0`$ up to this height. We have $`x\le1`$ by concavity and
$`D\ge d=\sqrt{1/4+3y^2/4}`$. Integration using $`y`$ as variable gives

```math
             \dot y^2\ge (77/20)^2-16+8/d>9
```

since $`d\le\sqrt{7/12}<.77`$. Moreover

```math
 \begin{split}
 (x+y^2/2)^{\displaystyle\cdot\cdot}
    &=\dot y^2-2/x^2-(x+3y^2)/D^3\\
    &\ge (77/20)^2-16+4/d-2/(1-y^2/2)^2>0 .
 \end{split}
```

Here $`x+3y^2\le4d^2`$. The last expression is positive even with $`d=.77`$ and $`y=2/3`$. The derivative of the quantity on the left starts at zero. The bounds therefore improve strictly and prove the claim.

For every subsequent positive height with positive speed,

```math
   \frac{d}{dt}\left(\frac{\dot y^2}2-\frac3y\right)
          =3\dot y\left(\frac1{y^2}-\frac{y}{D^3}\right)\ge0.
```

This extends through a binary of the base because the exterior velocity is continuous. The expression starts strictly positive at $`2/3`$. Thus $`y`$ grows at least linearly forever. There is no possible total collision. Only the base can have binary contacts. Ordinary continuation through those contacts follows from the square-root regularization below. On each bounded future interval the exterior acceleration is bounded past this height, and the binary contacts are isolated. For example in a binary neighborhood the regularized state is bounded, the derivative of the lifted gap at zero is bounded away from zero and the exterior distance is bounded away from zero. Smaller uniform binary windows then give positive elapsed time between visits to zero. The same escape holds backward in time. With $`H=|E|`$, the base length is at most $`2/H`$ once $`y>4/H`$ by the energy formula.

## Keeping the shapes close in both tails

Return to vector notation and put $`r=|y|,\ l=|x|`$. While $`l<r/2`$ and $`r`$ is sufficiently large, the exterior potential is at most $`8/(3r)`$ and the energy identity gives $`l\le2/H`$. The exact equation

```math
      \ddot y=-\tfrac32\left(
       \frac{y-x/2}{|y-x/2|^3}+\frac{y+x/2}{|y+x/2|^3}\right)
```

gives $`|\ddot y|\le6/r^2`$. Hence $`\ddot r\ge-6/r^2`$ and $`\dot r^2/2-6/r`$ is nondecreasing while $`\dot r>0`$. If $`\dot r>c>0`$ at the start of the tail, make the starting radius large enough that $`\dot r>c/2`$ continues and $`2/H<r/2`$. These inequalities persist by continuation, including at internal binaries. The exterior velocity tends to a vector of positive norm by integration of the acceleration. The same argument works in reversed time.

The normalized shape tends uniformly to the base binary as $`l/r\to0`$, by the definition of the shape sphere in Jacobi vectors. Choose the two starting radii so large that each of the two tails stays within $`\epsilon/2`$ of that point. Choose ordinary times on the reference motion satisfying these strict starting tests. On the compact segment between them the reference is on the given great circle. Binary-regularized positions depend continuously on initial data, uniformly on this segment. To see this around a binary, use $`x=u^2`$ in complex coordinates and $`dt/ds=|u|^2`$. Lifted motion is smooth in $`s`$ and parameters, and the time map is strictly increasing even where its derivative vanishes. Its local inverses then vary continuously on closed interior windows. Finitely many such windows suffice. The mass radius stays positive. We get an open neighborhood in the fixed energy and zero spin surface with the stated shape and escape bounds throughout both time directions, so far allowing regularized base contacts.

## Removing every binary

We give details because the reference may have infinitely many collisions. Let $`p_x=\dot x/2`$, $`p_y=2\dot y/3`$ be the canonical momenta. The fixed $`(E,J)`$ surface in centered phase space has dimension six and smooth volume induced by
$`\delta(\mathcal H-E)\delta(\mathcal J)\,dx\,dy\,dp_x\,dp_y`$, using the Hamiltonian and momentum functions. This is the usual local change of variables to the two indicated levels. Independence holds at the reference initial state and at every ordinary zero-spin state here. Indeed vanishing of the momentum derivatives of a linear combination involving energy would require pure rotation, hence zero velocity at zero spin. At rest the potential gradient cannot vanish by homogeneity. The ordinary Hamiltonian flow preserves this volume by conservation and preservation of ambient volume in coordinates with those first two variables.

First, initial states meeting a binary at a finite time form a null set. In the base chart take $`\eta=2\bar u p_x`$ and multiply $`\mathcal H-E`$ by $`|u|^2`$. The regularized energy equation at $`u=0`$ is $`|\eta|^2/4=1`$, with $`u_s=\eta/2`$. Spin is $`u\wedge\eta/2+y\wedge p_y=0`$. The collision section has dimension four, since $`y\ne0`$. Flowing it adds at most one dimension. For a first contact the earlier arc is ordinary, so this covering by smooth images away from the contact uses regularized time near the contact and ordinary flow elsewhere. Countably many chart and time restrictions suffice, also for backward first contacts. Permute the labels for the other pairs.

Next let $`J_x=x\wedge p_x`$. On the escaping ends

```math
                   |\dot J_x|\le C l^2/r^3\le C'/r^3 .
```

The inner force gives no torque and the difference of the other forces is bounded by $`C l/r^3`$ by the mean-value theorem. Thus $`J_x`$ has limiting values in the two directions, with tail errors at most $`C''/(1+|t|)^2`$, uniformly after restricting to a smaller initial neighborhood. It is continuous through a base binary, where its value is zero. The limiting values are continuous by uniform convergence, using $`J_x=-y\wedge p_y`$ on the ends.

The set with either limiting value zero has volume zero. It suffices to work with ordinary collision-free data after the first null set is removed. At large positive time the image of the set with zero future limit has

```math
      c_1 t< r<c_2 t,\qquad \dot r>c_3,\qquad
      0<l\le2/H,\qquad |J_x|\le C/t^2 .
```

The upper bound on $`r`$ follows from the integrated exterior acceleration. In polar canonical coordinates the volume before the level restrictions is

```math
    dr\,d\theta_y\,dp_r\,dJ_y\ dl\,d\theta_x\,dp_l\,dJ_x.
```

Eliminate $`J_y=-J_x`$, then the outward $`p_r`$ by energy. The Jacobian factor is $`1/\dot r\le1/c_3`$. Energy also gives $`|p_l|\le C_4/\sqrt l`$ on this region. The volume is therefore at most

```math
         C_5\,t\,t^{-2}\int_0^{2/H} l^{-1/2}\,dl \ \longrightarrow\ 0 .
```

Pull back by the ordinary flow to conclude. Reverse time for the other limit.

Choose a point outside these three null sets, with a scalene noncollinear initial shape. Such shapes have full measure locally at the reference since the two momentum constraints can there be solved for two velocity coordinates. Both limiting inner momenta are nonzero. Thus $`|J_x|`$ is bounded below eventually in both directions, uniformly on a neighborhood. The energy estimate $`|p_x|\le C_4/\sqrt l`$ now bounds $`l`$ away from zero there. All remaining intervals form a compact collision-free arc, so these properties hold on an open set with a common positive separation. Finally change units for other equal masses, $`G`$ and negative energies, using Newtonian similarity. This proves the theorem. $`\square`$

The reference and all bootstrap constants can also be checked using just rational inequalities. The two decisive ones at the height cut are

```math
 (77/20)^2-16+8/.77>9,\qquad
 (77/20)^2-16+4/.77-2(9/7)^2>0 .
```

No assumption about the extent of chaos or the stability of a collision orbit is used.
