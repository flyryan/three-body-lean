# Reconstructing a spatial collision

[Subject index](README.md#background-for-the-size-calculations) · [Reader’s guide](../SizeRecords.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

An isolated binary collision has a convergent Puiseux expansion in physical time. The coefficient of $`|t-t_c|^{4/3}`$ in the center-of-mass inertia identifies the colliding mass pair among known masses. For generic collision directions, coefficients through order $`13/3`$ reconstruct the complete collision initial data up to orthogonal transformations and permutations of equal masses. The same order suffices to recover both conserved quantities on an open dense set, with the masses and gravity as the only supplied parameters.

Analytic continuation and the separation law $`|x|\asymp |t-t_c|^{2/3}`$ are classical. The result here uses higher coefficients of the single scalar inertia observable to recover the collision direction. [Sundman, *Mémoire sur le problème des trois corps*](https://doi.org/10.1007/BF02422379), [Kustaanheimo and Stiefel, *Perturbation theory of Kepler motion based on spinor regularization*](https://doi.org/10.1515/crll.1965.218.204), [Zhao, *Quasi-Periodic Almost-Collision Orbits in the Spatial Three-Body Problem*, §3](https://doi.org/10.1002/cpa.21539).

## Collision data and statement

Let bodies 1 and 2 collide, with all three masses and $`G`$ positive. Use Jacobi coordinates and constants

```math
\begin{gathered}
 x=q_2-q_1,\qquad y=q_3-\frac{m_1q_1+m_2q_2}{m},\qquad
 m=m_1+m_2,\qquad \mu=\frac{m_1m_2}{m},\qquad \nu=\frac{mm_3}{m+m_3},\\ \alpha=\frac{m_1}{m},\qquad \beta=\frac{m_2}{m},\qquad \kappa=Gm_1m_2,\qquad C_*=Gmm_3,\\ V(x,y)=-Gm_3\left(\frac{m_1}{|y+\beta x|}+\frac{m_2}{|y-\alpha x|}\right),\qquad
 I=\mu|x|^2+\nu|y|^2.
\end{gathered} \tag{1}
```

The collision data are $`E`$, $`y_c\ne0`$, $`v_c=\dot y(t_c)`$, and the common limiting unit direction $`n=\lim_{t\to t_c}x(t)/|x(t)|`$ of the regularized orbit. Let $`Y=|y_c|`$, $`e=y_c/Y`$, and $`\chi=n\cdot e`$. Assume $`\chi\ne0`$ and, when $`m_1\ne m_2`$, assume $`\chi^2\ne3/5`$. These conditions omit finitely many latitude circles for a fixed nonzero $`y_c`$.

**Theorem.** Suppose an isolated binary collision is observed from an incoming or outgoing Newtonian branch. Among regularized binary passages with the given positive masses, $`G`$, and either the given energy $`E`$ or the given angular-momentum magnitude $`|L|`$, the coefficients through order $`13`$ in $`s=\sqrt[3]{t-t_c}`$ of $`I`$ determine the colliding pair and the collision data up to a common $`O(3)`$ transformation and permutations of equal masses. On the proper rotation quotient, the resulting fiber consists of at most two points, related by reflection if distinct. The recovered data determine both local Newtonian branches of the analytic binary continuation. When $`y_c`$ and $`v_c`$ are collinear, the coefficients through order $`12`$ suffice because $`n\cdot v_c`$ is determined by $`\chi`$.

The result uses exact coefficients of a one-sided germ at the collision. The coefficient of $`s^4`$ is positive, so $`I`$ is $`C^{1,1/3}`$ with sharp Hölder exponent at the collision. Its second derivative is unbounded there. No sampling-error or finite-difference bounds are needed for the theorem.

## Regularization and collision orders

For completeness, use the Kustaanheimo–Stiefel map $`Q\colon\mathbb C^2\to\mathbb R^3`$

```math
 Q(u)=\bigl(2\mathop{\mathrm{Re}}\nolimits(u_1\overline{u_2}),
             2\mathop{\mathrm{Im}}\nolimits(u_1\overline{u_2}),|u_1|^2-|u_2|^2\bigr),
 \qquad \rho=|u|^2=|Q(u)|.
```

With the real Euclidean inner product, $`DQ\,DQ^T=4\rho\mathop{\mathrm{Id}}\nolimits_3`$ and $`\ker DQ=\mathbb R\,iu`$ for $`u\ne0`$. For $`x=Q(u)`$ the cotangent lifts of $`p=\mu\dot x`$ satisfy $`w=DQ^Tp`$ and $`w\cdot iu=0`$. They obey $`w\cdot du=p\cdot dx`$. Dividing the constraint by the simultaneous circle action gives the canonical noncollision variables. In these variables the analytic Hamiltonian and clock are

```math
 K=\frac{|w|^2}{8\mu}-\kappa+\rho\left(\frac{|P|^2}{2\nu}+V(Q(u),y)-E\right),
 \qquad \frac{dt}{d\tau}=\rho,\qquad P=\nu\dot y.
```

The circle momentum $`w\cdot iu`$ is conserved by circle invariance. On its zero set and $`K=0`$, Hamilton's equations with this clock project to the physical equations away from $`u=0`$. At collision, $`|w_c|^2=8\mu\kappa`$. Any $`E,y_c,v_c,n`$ as above seed an analytic orbit by choosing $`w_c`$ on this sphere with $`Q(w_c)/|w_c|^2=n`$. The choices form one circle orbit, and invariance and uniqueness give the same physical projection.

An incoming isolated collision has such a lift. Bounded external forces give finite limits of $`y,P`$, and $`\rho\to0`$ gives $`|w|^2\to8\mu\kappa`$. A continuous initial circle representative extends on each noncollision part via the Hamiltonian ODE. The analytic equations give $`u'=w/(4\mu)`$ and $`w'\to0`$ as collision is approached, with primes here denoting $`\tau`$-derivatives. If $`\tau`$ tended to infinity, on each late unit interval $`u'`$ would have a fixed positive component in the direction of $`w`$ at the start of that interval, contradicting $`u\to0`$. The lift therefore arrives at finite $`\tau_c`$. The bounded analytic field gives a unique limit and continuation.

Writing $`\sigma=\tau-\tau_c`$, one has $`u=a_0\sigma+O(\sigma^3)`$, $`|a_0|^2=\kappa/(2\mu)`$, since $`w'_c=0`$. Thus $`t-t_c=\sigma^3(\kappa/(6\mu)+O(\sigma^2))`$. Taking the positive analytic cube root of the factor gives a real-analytic invertible map $`\sigma\mapsto s`$ near 0. In particular

```math
 r=|x|=a s^2 h(s),\qquad a^3=\frac{9\kappa}{2\mu},\qquad h(0)=1,\qquad h(s)=1+O(s^2).
 \tag{2}
```

The direction $`n(s)=x/r`$ is analytic at $`s=0`$ because numerator and denominator have the same vanishing order. Its deviation is in fact $`O(s^6)`$. The first-order external term in $`x`$ cancels by $`m_1\beta=m_2\alpha`$, so $`\nabla_x V=O(r)`$. The inner angular momentum $`L_{12}=x\times \mu\dot x`$ tends to zero by the energy bound $`|\dot x|=O(r^{-1/2})`$. Its derivative is $`-x\times \nabla_xV=O(r^2)=O(|t-t_c|^{4/3})`$, which gives $`L_{12}=O(|t-t_c|^{7/3})`$. Since $`|\dot n|=|L_{12}|/(\mu r^2)`$, one has $`\dot n=O(|t-t_c|)`$, as claimed. The angular part $`T_{\rm ang}=\mu r^2|\dot n|^2/2`$ of the relative kinetic energy is $`O(s^{10})`$. Also

```math
 y=y_c+v_c s^3+\tfrac12 a_c s^6+O(s^9),\qquad
 a_c=-\frac{C_*}{\nu Y^3}y_c.
 \tag{3}
```

Indeed the outer acceleration equals its central value $`-C_*y/(\nu |y|^3)`$ plus $`O(r^2)`$. Here $`y-y_c=O(|t-t_c|)`$ and $`r^2=O(|t-t_c|^{4/3})`$, so its deviation from $`a_c`$ is $`O(|t-t_c|)`$.

## Directional coefficients

Let $`V_0(y)=-C_*/|y|`$ and write the external potential as

```math
 V(rn,y)=V_0(y)+B(y,n)r^2+D(y,n)r^3+O(r^4).
```

The expansions of the two reciprocals give, with $`P_2(z)=(3z^2-1)/2`$ and $`P_3(z)=(5z^3-3z)/2`$,

```math
 B(y,n)=-\frac{Gm_3\mu}{|y|^3}P_2\left(n\cdot\frac{y}{|y|}\right),\qquad
 D(y,n)=-\frac{Gm_3\mu(\alpha-\beta)}{|y|^4}P_3\left(n\cdot\frac{y}{|y|}\right).
 \tag{4}
```

Denote $`B_0=B(y_c,n)`$, $`B_1=\nabla_y B(y_c,n)\cdot v_c`$, and $`D_0=D(y_c,n)`$, with $`n=n(0)`$. Equations (2)–(3) and the angular estimate give $`B(y(s),n(s))=B_0+B_1s^3+O(s^6)`$ and $`D(y(s),n(s))=D_0+O(s^3)`$.

Set $`A(s)=\nu|\dot y|^2/2+V(x,y)-E`$, the negative of the instantaneous inner two-body energy. The exact identity in the variable $`s`$ is

```math
 \frac{dA}{ds}=\nabla_xV\cdot\frac{dx}{ds},\qquad
 A=A_0+B_0r^2+D_0r^3+\frac47 B_1a^2s^7+O(s^8).
 \tag{5}
```

To obtain the second equality, differentiate $`x=rn(s)`$. The angular term in $`dA/ds`$ is $`O(s^9)`$ because $`n'(s)=O(s^5)`$. The radial term to degree six is $`B_0(r^2)'+D_0(r^3)'+B_1s^3(r^2)'`$. In the last term $`(r^2)'=4a^2s^3+O(s^5)`$, giving the factor $`4/7`$ after integration.

From radial energy and (2),

```math
 (2h+s h')^2=\frac4h-\frac{18}{\mu a^2}s^2(A+T_{\rm ang}).
 \tag{6}
```

A coefficient $`h_k`$ in $`h`$ enters degree $`k`$ on the left with factor $`4(k+2)`$ and in $`4/h`$ with factor $`-4`$. All other terms depend only on lower coefficients once (5) is used. This determines the coefficients of $`h`$ recursively. If the first change in $`A+T_{\rm ang}`$ is $`d_j s^j`$, the first change in $`h`$ is $`-a d_j s^{j+2}/(\kappa(j+5))`$. Consequently the change in the coefficient of $`s^j`$ in $`\kappa/r`$ is $`d_j/(j+5)`$.

Use $`I''=4E+2\kappa/r-2V`$ with physical-time derivatives. Let $`c_k=[s^k]I`$ and $`q_j=[s^j]I''`$, where the bracket denotes a Laurent coefficient in $`s`$. Then $`q_j=(j+6)(j+3)c_{j+6}/9`$ at the indices used below. A sequence of baseline coefficients can be computed from (6) using only known data. In the following expression define $`Y_b(s)=y_c+v_c s^3+\tfrac12 a_c s^6`$ and choose $`b`$ equal to $`0`$ or $`B_0`$:

```math
 \mathcal F_b(s)=4E+\frac{2\kappa}{a s^2 h_b(s)}-2V_0(Y_b(s))-2b a^2s^4h_b(s)^2,
 \qquad (2h_b+s h_b')^2=\frac4{h_b}-\frac{18}{\mu a^2}s^2\bigl(A_0+b a^2s^4h_b^2\bigr),
 \quad h_b(0)=1. \tag{7}
```

Only coefficients of $`h_b`$ through degree eight are needed. In particular the baseline is a finite arithmetic computation. Equations (5)–(7) give

```math
\begin{aligned}
 q_{-2}&=2\kappa/a,& q_0&=4E+2C_*/Y+2A_0/5,\\ q_4-[s^4]\mathcal F_0&=-\frac{16}{9}a^2B_0,&
 q_6-[s^6]\mathcal F_{B_0}&=-\frac{20}{11}a^3D_0,\\ q_7&=-\frac{40}{21}a^2B_1.&&
\end{aligned} \tag{8}
```

For the degree-four difference, the first change in $`A`$ is $`B_0a^2s^4`$, while $`V`$ acquires the same term. The response in $`I''`$ is $`2(1/9-1)B_0a^2`$. At degree six with $`B_0`$ included in the baseline, the corresponding response is $`2(1/11-1)D_0a^3`$. The radial coefficient at degree seven receives $`\tfrac1{12}(\tfrac47 B_1a^2)`$, and the direct external potential coefficient at that degree is $`B_1a^2`$. The radial contributions from $`A_0,B_0,D_0`$ are even through that degree, and $`V_0(Y_b(s))`$ has only powers divisible by three, so their coefficient at degree seven vanishes.

## Recovering the collision initial data

The cusp coefficient is

```math
 c_4=\frac94 q_{-2}=\mu a^2,
 \qquad c_4^3=\frac{81}{4}G^2\frac{(m_1m_2)^3}{m_1+m_2}.
 \tag{9}
```

The right-hand side is strictly increasing in either colliding mass with the other fixed. Any two pairs in a triple share one mass. Thus the three possible values distinguish the colliding pair except for permutations of equal masses. The regularized expansion starts with $`c_0+c_3s^3+c_4s^4`$, giving $`I'(t_c)=c_3`$ and the stated sharp regularity. In particular the smooth outer motion does not contribute to $`c_4`$.

Once the pair is selected, $`Y=\sqrt{c_0/\nu}`$ and $`e\cdot v_c=c_3/(2\nu Y)`$. At collision $`L=y_c\times \nu v_c`$ by the vanishing of $`L_{12}`$. If $`E`$ is given, $`q_0`$ gives $`A_0`$, hence $`|v_c|^2=2(A_0+C_*/Y+E)/\nu`$ and $`|L|`$. If $`|L|`$ is given, use

```math
 |v_c|^2=(e\cdot v_c)^2+\frac{|L|^2}{\nu^2Y^2},\qquad
 q_0=\frac{18}{5}E+\frac85\frac{C_*}{Y}+\frac25\frac{\nu|v_c|^2}{2}
```

to obtain $`E`$, then $`A_0`$. Thus the Gram matrix of $`y_c,v_c`$ is known before any directional calculation.

Use $`q_4`$ and (8) to recover $`B_0`$, hence $`\chi^2`$ from (4). For unequal colliding masses, use $`q_6`$ to obtain $`D_0`$. Its dependence on $`\chi`$ in (4) is odd, with zeros at $`0,\pm\sqrt{3/5}`$. For the two choices at known generic $`\chi^2`$, it specifies the sign of $`\chi`$. For equal colliding masses the sign amounts to exchanging those bodies. Finally, differentiating (4) in the direction $`v_c`$ gives

```math
 B_1=-\frac{Gm_3\mu}{2Y^4}
 \left(6\chi(n\cdot v_c)+(3-15\chi^2)(e\cdot v_c)\right).
 \tag{10}
```

The known $`q_7`$ and nonzero $`\chi`$ now determine $`n\cdot v_c`$. The three vectors $`y_c,v_c,n`$ have a fully specified Gram matrix, which determines their common orthogonal orbit. A proper rotation can differ from this identification only by the orientation of a spanning triple. If $`v_c`$ is collinear with $`y_c`$, the last dot product is already known after $`\chi`$ is recovered. This proves the reconstruction and, by uniqueness of the seeded KS continuation, the claim about the two local Newtonian branches.

## Sharp order for spatial collision data

Suppose $`y_c,v_c`$ are independent and $`0<|\chi|<1`$. Hold the masses, $`E,y_c,v_c`$ and $`\chi`$ fixed while moving $`n`$ around the circle $`n\cdot e=\chi`$. This family keeps $`|L|`$ fixed. Equation (5) through degree six depends on $`n`$ only via $`B_0,D_0`$, which are constant on this circle. The same is true of the external potential through degree six by (3)–(4). The radial recursion therefore makes $`I''`$ through degree six independent of the azimuth. The missing integration coefficients $`c_0,c_3`$ are fixed by $`y_c,v_c`$. Thus every inertia coefficient through degree $`12`$ is constant on the family. But $`n\cdot v_c`$ varies on this circle, and differing values give inequivalent Gram matrices. By (8) and (10) these values give differing $`c_{13}`$. For noncoplanar collision data the azimuth can be varied arbitrarily close to the given seed with a nonzero first derivative of $`n\cdot v_c`$. The reconstruction order $`13/3`$ is therefore sharp on the generic spatial locus, even when both conserved invariants are known.

## Exact check

A direct rational Taylor evaluation of the KS equations and reversion of the cubic clock were carried out for $`(m_1,m_2,m_3,G)=(1,2,4,2)`$, $`E=1/5`$, $`y_c=(3,0,4)`$, $`v_c=(1,2,0)`$, and $`u'_c=(1,1,1,0)`$ in real coordinates $`(\mathop{\mathrm{Re}}\nolimits u_1,\mathop{\mathrm{Im}}\nolimits u_1,\mathop{\mathrm{Re}}\nolimits u_2,\mathop{\mathrm{Im}}\nolimits u_2)`$. This gives $`a=3`$, $`n=(2,2,1)/3`$, $`\chi=2/3`$, and $`n\cdot(y_c\times v_c)=-2/3`$. In this check, one obtains the same nine values by composing the KS inertia with the reverted clock and by evaluating the coefficient formulas. The exact calculation is reproduced by `research/verify_collision_trace_coefficients.py`.

| Coefficient | Exact value |
| --- | --- |
| $`c_0`$ | $`300/7`$ |
| $`c_3`$ | $`72/7`$ |
| $`q_{-2}`$ | $`8/3`$ |
| $`q_0`$ | $`354/35`$ |
| $`q_2`$ | $`15/343`$ |
| $`q_4-[s^4]\mathcal F_0`$ | $`128/1125`$ |
| $`q_6-[s^6]\mathcal F_{B_0}`$ | $`448/12375`$ |
| $`q_7`$ | $`1856/4375`$ |
| $`q_8`$ | $`-279719309/11764900000`$ |

## Reconstruction without supplied conserved quantities

The coefficients through degree thirteen in $`s`$ suffice without
known energy or momentum on an open dense subset of collision seeds.
The coefficient $`q_2=4aA_0^2/(35\kappa)`$ determines the magnitude of
$`A_0`$. For each sign, $`q_0`$ fixes $`E`$. The quadrupole and octupole
inferred from the two subsequent even coefficients must come from a
single physical direction. This compatibility generically determines
the sign.

To prove separation, put $`z=aA_0/\kappa`$, $`p=a^3B_0/\kappa`$,
$`l=a^4D_0/\kappa`$, and $`k=a^5F_0/\kappa`$, where $`F_0`$ is
the coefficient of $`r^4`$ in $`V(rn,y_c)`$. The even part of the
radial recursion through degree ten in $`s`$ uses

```math
 \frac{a}{\kappa} A(s)=z+p s^4h^2+l s^6h^3+k s^8h^4
 \quad\text{in its even coefficients through degree eight}.
```

Indeed $`y-y_c=O(s^3)`$, the first correction to $`y`$ is odd,
and $`n(s)-n(0)=O(s^6)`$. The varying quadrupole first affects
$`A`$ in degree seven. The first odd term of $`h`$ is thus of degree nine
and cannot affect the even coefficients in use. Angular kinetic energy starts
in degree ten. Thus, writing $`u=s^2`$, the even coefficients in
$`h`$ are obtained through degree five in $`u`$ by

```math
 (h+u\partial_u h)^2
 =h^{-1}-u\bigl(z+p u^2h^2+l u^3h^3+k u^4h^4\bigr).
```

In $`I''`$, subtract $`4E-2V_0(y)`$ and divide by $`2\kappa/a`$.
For the specified even coefficients the result is
$`(u h)^{-1}-p u^2 h^2-l u^3 h^3-k u^4 h^4`$. Straight coefficient
comparison gives

```math
\begin{array}{c|l}
 \text{degree in }s & \text{coefficient}\\ \hline
 2& 2z^2/35\\ 4&4(-50p+z^3)/225\\ 6&(-61250l+29400pz+387z^4)/67375\\ 8&4(-590625k+393750lz+5500pz^2+1213z^5)/2559375 .
\end{array}
\tag{11}
```

The outer potential term $`V_0(y)`$ contributes in degree six,
but has no terms of degrees two, four or eight. This follows from
the expansion (3) and the order-nine remainder.

Fix masses, $`y_c,v_c,n`$, and vary the collision energy, equivalently
vary $`z`$ with $`p,l,k`$ fixed. The opposite sign $`z'=-z`$
would require $`p'=p-z^3/25`$ by the degree-four observation. It changes
$`E`$ by $`A_0/5`$ and the outer kinetic energy by $`-9A_0/5`$.
The consequent change in the degree-six coefficient of $`V_0(y)`$
is linear in $`z`$: its only changed argument there is $`|v_c|^2`$,
which enters linearly. The degree-six equation in (11) therefore
expresses $`l'`$ as a polynomial in $`z`$ of degree at most four.
For unequal colliding masses, put $`t'=(\chi')^2`$, which is affine
in $`p'`$ by (4). The octupole law requires
$`(l')^2=C\,t'(5t'-3)^2`$ for a fixed $`C>0`$. The left side is
polynomial in $`z`$ of degree at most eight, and the right side has
degree nine with nonzero leading coefficient. Thus this necessary
condition for the opposite sign holds at only finitely many energies.
For equal colliding masses the octupole law requires $`l'=0`$. The
degree-six row of (11) has a nonzero $`p'z'`$ coefficient, and
$`p'z'-pz=-2pz+z^4/25`$. The $`z^4`$ terms in the row cancel between
the two sign choices, and the outer correction is linear. The
inferred $`l'`$ therefore has a nonzero fourth-degree term and can
vanish at only finitely many energies. At $`z=0`$ both signs
coincide. Outside the compatibility zero set and the directional
exceptions, the recovered sign and the coefficients through degree
thirteen determine both invariants and the complete collision data.
The nonzero compatibility condition is open and dense because it
is continuous in all data and polynomial and nonzero on each energy
line. The azimuthal ambiguity through degree twelve proved above
makes the degree-thirteen bound sharp generically, even without
supplied invariants.

The degree-eight curvature coefficient is an additional independent
consistency check when both signs pass the octupole constraint. In
that row of (11) the fourth Legendre coefficient is

```math
 F_0=-\frac{Gm_3(m_1\beta^4+m_2\alpha^4)}{Y^5}
           \frac{35\chi^4-30\chi^2+3}{8}.
```

It is fixed by the recovered quadrupole and can be checked directly.

An exceptional ambiguity actually occurs. Take
$`m_1=m_2=1,\ m_3=30,\ G=Y=1`$, with $`e\cdot v_c=n\cdot v_c=0`$ and
outer kinetic energy $`1`$. Choose $`z^3=-50`$ and $`p=65`$, so that
$`a^3=9`$ and $`\chi^2=1/81`$. The other sign has $`p'=67`$,
$`(\chi')^2=1/405`$, and outer kinetic energy $`1-9A_0/5>0`$.
Both seeds can realize the two zero velocity dot products in space.
They match $`c_0,c_3,q_{-2},q_0,q_2,q_4`$ by construction.
Here $`l=l'=0`$ by the equal pair masses, and $`q_6`$ agrees because
$`p+p'=132=(33/8)C_*/(\nu Y^3)`$.
All the intervening odd curvature terms vanish through degree seven
by the two zero dot products. Thus the inertia coefficients agree
through degree thirteen, although the two sets of conserved quantities
differ. For degree eight, the fourth Legendre formula gives
$`k'-k=-199a^2/162`$, and the change in the last row of (11) is
a positive constant times $`-590625(k'-k)-2646z^5>0`$.
The degree-fourteen inertia coefficient distinguishes these two seeds.

## Global consequence for initial states with a binary endpoint

Suppose the reference orbit has an isolated binary as its first finite
endpoint in either time direction. Assume the relevant directional and
coefficient conditions of a recovery theorem above. Compare it against
*any* initially collision-free three-body state with the same masses
and gravity whose inertia agrees on an open interval about the initial time. For the recovery criterion that assumes a known invariant, also fix the energy or angular-momentum magnitude.

The analytic identity theorem propagates equality through the common
ordinary interval. A comparison orbit cannot end earlier: at a finite
Newtonian endpoint the least distance goes to zero, hence
$`I''=4E+2U`$ tends to positive infinity, while the reference inertia
is analytic there. The same argument with the roles reversed excludes
the comparison orbit remaining ordinary at the reference collision time.
At that time it has the same positive limiting inertia and therefore
also a binary, by the finite-endpoint classification. The Puiseux
coefficients now agree on the common incoming or outgoing side. They
determine the limiting collision data, and uniqueness of the KS
continuation carries the resulting state identification back to the
observation time. Thus this is a global classification of the inertia
fiber through the stated initially ordinary reference, with no
restriction that the comparison orbit was known to have a collision.
