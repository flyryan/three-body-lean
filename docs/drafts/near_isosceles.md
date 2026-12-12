# Almost isosceles motion with an escaping body

[Subject index](README.md#escape-and-long-term-predictions) · [Reader’s guide](../AlmostSymmetric.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_isosceles_escape.py)

**Research draft.** The full argument has not been verified in Lean.

This proposed counterexample to [Question 3](https://arxiv.org/pdf/1412.2263#page=17) allows escape in both directions of time. The bounded-motion version remains separate. See the [worked example and its numerical checks](../../checks/README.md#checking-the-almost-symmetric-flyby).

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
    &=\dot y^2-2/x^2-(x+3y^2)/D^3\\ &\ge (77/20)^2-16+4/d-2/(1-y^2/2)^2>0 .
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

## Explicit rational counterexamples

The open-set argument above uses no numerical integration. The following independent construction identifies individual solutions and gives uniform estimates even as the initial tilt tends to zero.

**Proposed quantitative form of AY.** With the same units and $`x=(1,0),\,\dot x=y=0`$, let

```math
        \dot y=\frac{77}{20}\big(2s\sqrt{1-s^2},\,1-2s^2\big),
                      \qquad 0<|s|\le1/1000.                    \tag{AY1}
```

Then $`E=-71/1200`$ and $`J=0`$. The solution is complete and collision-free. All gaps exceed $`s^2`$ at all times. Its distance on the unit shape sphere from the isosceles circle $`x\cdot y=0`$ is at most $`\arcsin(4|s|)`$. For sufficiently small positive times it leaves that circle and forms a scalene, noncollinear triangle. The velocity of the third body relative to the midpoint has nonzero components both parallel and perpendicular to the base. For example put $`s=2n/(n^2+1)`$ with any integer $`n\ge2000`$. The square root is $`(n^2-1)/(n^2+1)`$ and **all** initial positions and velocities can be rational. With the center fixed, $`\dot q_1=\dot q_2=-\dot y/3,\ \dot q_3=2\dot y/3`$. At $`n=10^6`$ the angular bound is below $`0.00046`$ degrees. A starting instant may equally be chosen later to have an ordinary scalene triangle, with rationality asserted at (AY1).

The symmetry $`x(-t)=x(t)`$, $`y(-t)=-y(t)`$ follows by time reversal, inversion and exchange of the two equal base masses. It suffices to prove the estimates for $`t\ge0`$.

### Equations for the finite certificate

Rotate the axes so that the initial $`\dot y`$ is vertical. Then the complex base gap at zero is $`(\sqrt{1-s^2}+i s)^2`$. Use the lift $`x=u^2,\ dt/d\sigma=l=|u|^2`$, and primes in $`\sigma`$. Factor out $`s`$ in the four transverse components:

```math
 \begin{split}
  f=s^2,\quad u=a+i s b,\quad u'=c+i s d,\quad
  y=s X+i Y,\qquad \dot y=sP+iQ,\\ l=a^2+fb^2,\quad x=x_1+i s x_2,\quad
  x_1=a^2-fb^2,\quad x_2=2ab.
 \end{split}
```

Define

```math
  S=Y^2+fX^2+l^2/4,\quad T=x_1X+x_2 Y,\quad
  r_\pm=\sqrt{S\pm sT},\quad K=1/(r_+r_-),\quad
  U=r_++r_-,\quad z=1/U .
```

Only in this calculation $`U`$ denotes this sum of lengths. The two external forces in the gap equations use

```math
 \begin{split}
 M&=(r_-^{-3}+r_+^{-3})/4=UK^2(2SK-1)/4,\\ D&=(r_-^{-3}-r_+^{-3})/(2s)=T z K^2(2SK+1),\\ F&=-Mx+sDy,\qquad g=-6My+3sDx/2 .
 \end{split}
```

In fact $`\ddot x=-2x/l^3+2F,\ \ddot y=g`$. Rationalizing the difference of the two inverse cubes gives the formula regular at $`s=0`$. The inner energy
$`h=|\dot x|^2/4-1/l=E+UK-(Q^2+fP^2)/3`$
satisfies $`|u'|^2=1+hl`$, and $`u''=hu+l\bar u F`$. This gives a polynomial system

```math
 \begin{split}
 a'&=c,\quad b'=d,\quad
 c'=(h-l^2M)a+flD(aX+bY),\\ d'&=(h-l^2M)b+lD(aY-fbX),\\ X'&=lP,\quad Y'=lQ,\quad
 P'=l(-6MX+3Dx_1/2),\quad Q'=l(-6MY+3fDx_2/2),\\ C&=SS'-fTT',\quad K'=-K^3 C,\quad U'=z(S'+KC),\quad
 z'=-z^2 U',\quad t'=l,\quad f'=0 .
 \end{split}                                                    \tag{AY2}
```

Substitute the first derivatives into $`S',T'`$. In the order $`(a,b,c,d,X,Y,P,Q,K,U,z,t,f)`$ the initial data are
$`(\sqrt{1-f},1,0,0,0,0,0,77/20,4,1,1,0,f)`$.

For all $`0\le f\le10^{-6}`$ the [certified integrations](../../checks/research/verify_isosceles_escape.py) of [these equations](../../checks/src/near_isosceles.py) on $`0\le\sigma\le16`$ give the following bounds with $`\mathcal J=a d-b c`$ and $`B=\sqrt{-h b^2+d^2}`$.

```math
 \begin{gather}
 S-.001|T|>.2,\quad h<0,\qquad
         l>.1\ \ \text{or}\ \ \mathcal J>1,\\ I=l^2/2+2(Y^2+fX^2)/3>1/4,\qquad
              |2T/(\sqrt3 I)|<3.2,\qquad T(1/2)>1.              \tag{AY3}\\ \text{At }16:\quad 12<t<13,\quad r=|y|>20,\quad \dot r>1.4,\quad
 \\ h<-.62,\quad B<1,\quad \mathcal J>1.2,\quad |P|<2.1,\quad |X|<2r.
                                                                    \tag{AY4}
 \end{gather}
```

The actual inner angular momentum is $`J_x=s\mathcal J`$. Wherever $`h<0`$, $`J_x^2\le l|u'|^2\le l`$. Thus the alternative in (AY3) excludes a base collision with the stated margin, even if the horizontal component of the square root vanishes. The first inequality excludes the other collisions. These strict bounds on the polynomial solution also justify its interpretation by continuation from the ordinary start. At $`\sigma=1/2`$ we have $`x\cdot y=sT\ne0`$. Near zero the first derivative of this dot product is already nonzero, the base is longer than both other sides and the area has nonzero derivative. Thus the triangle is scalene and noncollinear immediately after zero.

### The infinite tail

Starting at (AY4), bootstrap

```math
        h<-\tfrac12,\qquad \dot r>1.2,\qquad |P|<4,\qquad
                B<3/2,\qquad \mathcal J>1 .
```

Then $`l\le2`$, $`|a|\le\sqrt2`$, $`|b|<3/\sqrt2`$, $`|X|<(10/3)r`$ by integration, and $`r_\pm\ge.95r`$. The exterior acceleration is at most $`4/r^2`$, so $`\dot r^2\ge1.4^2-8/20>1.2^2`$. Writing $`F`$ as half the difference of the fields at $`y-x/2`$ and $`y+x/2`$ gives $`|F|\le l/(.95r)^3`$. Since $`\dot h=\dot x\cdot F`$ we obtain $`|\dot h|\le4/r^3`$.

By the mean-value estimate on $`z\mapsto z^{-3/2}`$ at the two squared distances,

```math
          |D|\le(3/2)|T|/(.95r)^5<25/r^4,\qquad M<.59/r^3 .
```

Here $`|T|\le(20/3+6)r`$. The torque and the transverse exterior equation now give

```math
           |\dot{\mathcal J}|=|D\,x\wedge y|\le50/r^3,\qquad
           |\dot P|\le6M |X|+3|D|l/2<13/r^2.
```

Differentiating $`B^2`$ using (AY2) cancels its pure oscillator term. The upper growth of $`B`$ satisfies

```math
 \dot B\le\frac{|\dot h|B}{2(-h)}+lM|b|+|D|\,|aY-fbX|
               \le46/r^3 .
```

Use $`|aY-fbX|\le\sqrt l\,r`$. These estimates integrate with
$`\int dt/r^3\le1/960`$ and $`\int dt/r^2\le1/24`$, strictly improving every bootstrap bound. No finite singularity can intervene, since $`J_x^2>s^2`$, all three gaps have positive lower bounds and velocities are bounded by energy for each fixed $`s\ne0`$. The shape coordinate normal to the isosceles great circle is $`2sT/(\sqrt3 I)`$. The tail bound for $`T`$ and $`I\ge 2r^2/3`$ make its modulus less than $`4|s|`$ there. Together with (AY3) and reflection this gives the asserted global bound.

### How to check the finite calculation

Split at $`0,1/2,2,6,12,16`$ in $`\sigma`$, carrying the full terminal box to each new piece. On these five pieces the step denominators are $`(64,32,24,16,16)`$ for the first check, and each denominator increases by eight for the second. The first has 336 cells, 196 fractional bits and Taylor prediction orders 34 and 12 for center and linear transport. The second has 464 cells, 224 bits and orders 38 and 15. They give respective upper bounds $`3.133`$ and $`3.085`$ for $`|2T/(\sqrt3 I)|`$. Both give $`r>20.63`$, $`\dot r>1.407`$ and $`\mathcal J>1.211`$ at the tail cut. The tests check every stated strict inequality on whole cells or on the indicated endpoint. An independent substitution into the unregularized acceleration equations uses 64 nonsymmetric states and detects 128 sign errors deliberately introduced as controls.

Here is the signed error enclosure used by the computation. It applies also to affine input columns. On a cell of length $`\Delta`$ scaled to $`[0,1]`$ let $`P`$ be the nominal polynomial, $`p`$ its truncation at the lower order, $`V`$ the lower order polynomial predictor for the fundamental matrix at $`p`$, with $`V(0)=\mathrm{Id}`$. Check the full residuals $`R`$ of $`P`$ and $`D`$ of $`V`$ by absolute coefficient sums as in AW. For an incoming difference $`z`$ from the center approximate the true state by $`P+Vz`$. For component bounds $`|z|\le b`$, suppose the total difference from $`P`$ stays below $`w`$. The remaining error has zero initial state and is forced by terms bounded by

```math
                         R+D b+N(w) .
```

Here $`N`$ bounds $`\Delta|F(P+\delta)-F(P)-DF(p)\delta|`$ for $`|\delta|\le w`$, using $`F`$ now for the polynomial field. At a product of nodes with bounds $`p_i^*`$ at $`p`$, $`h_i`$ for the shift from $`p`$ to $`P`$, $`w_i`$ for the increment and $`n_i`$ for its part beyond the linearization, use

```math
               p_1^* n_2+p_2^* n_1+h_1w_2+h_2w_1+w_1w_2
```

before the step factor. The remaining linear coefficient is bounded in modulus by $`A\ge\Delta|DF(p)|`$ via interval differentiation. Require

```math
         \sup|V|b+\exp(A)(R+Db+N(w))<w
```

componentwise, using the outward exponential majorant of AW. This proves the enclosure by a first-exit argument. The second term alone bounds the new independent error at the cell end. Transport each previous independent error through the **signed** matrix $`V(1)`$, taking entrywise absolute values only when summing effects. Matrix products rounded down by less than one last-place unit per entry cost at most that unit times the sum of previous error radii in each output component. Similarly each normalized input column costs one unit. All these allowances enter the new error. The [transport code](../../checks/src/lineup.hpp) uses the [graph rules](../../checks/src/global_variations.hpp) for both passes. $`\square`$
