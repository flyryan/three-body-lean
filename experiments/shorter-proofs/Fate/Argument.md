# Comparing final motions without classifying all solutions

> **Experimental.** The [assembled file](LeanWork.lean) stops at a diameter estimate. The direct implication for final motion is a proposal.

The target is `Signal.same_outcome` with no `Classifies` argument. Each comparison starts from a known pattern on one side. There is no assertion here that all possible patterns have been exhausted, or that sparse observations work.

Use the relative energy $`E`$, positive potential $`U`$ and barycentric inertia $`I`$. At each ordinary time write $`J=I'/2`$. Then

```math
J'=2E+U,\qquad J^2\le 2I(E+U).
```

The second inequality is Cauchy in mass coordinates. The first derivative of the inertia is continuous even at an isolated binary. Equality of inertia histories implies equality of ordinary times by the contact test. Hence $`U_1-U_2`$ is constant on the common ordinary set.

The square of the diameter is bounded above and below by fixed multiples of $`I`$. This settles boundedness and recurrent excursions, leaving only $`I\to\infty`$. If some distance stays below a constant at each large time, the same pair works throughout a tail. Indeed two such choices at once would bound the diameter, and an interval is connected. Otherwise there are arbitrarily late dates at which all distances are arbitrarily large.

## A bounded pair

Let $`a,b,c`$ be the masses, $`T=a+b+c`$, $`\mu=bc/(b+c)`$, $`\nu=a(b+c)/T`$. Suppose the pair $`b,c`$ has bounded relative vector $`X`$. Write $`Y`$ for the vector from its center to $`a`$, $`r=|Y|`$, $`S=\nu r^2`$. Then $`r\to\infty`$, $`I-S=\mu |X|^2`$ is bounded. The exterior equation holds even at internal encounters by continuity of the exterior force and removability for the derivative of the exterior velocity.

Total angular momentum is conserved across these encounters. The inner term $`X\times X'`$ extends continuously by zero since $`|X| X'`$ extends by zero. Each derivative of the sum therefore has removable singularities. The inner term stays bounded by the energy identity, so $`Y\times Y'`$ stays bounded. In particular

```math
r^2r''=\frac{|Y\times Y'|^2}{r}+ r\,Y\cdot Y'' \ \longrightarrow\ -GT.
```

Eventually $`r'`$ decreases to some $`v\ge 0`$. Comparing $`r'^2-2k/r`$ with its limit for $`k`$ just above and below $`GT`$ gives $`r(r'^2-v^2)\to 2GT`$. Thus with $`A=\nu v^2`$,

```math
\frac{J^2}{I}\longrightarrow A,\qquad
\sqrt I\,(S''/2-A)\longrightarrow B=GT\nu^{3/2}.
```

The first limit uses the boundedness of $`X\cdot X'`$ and the second uses $`S''/2=\nu(r'^2+r r'')`$. Also $`\sqrt I=O(t)`$. These formulas require no expansion in powers of time.

For every ordinary configuration Jensen's inequality on the three squared mutual distances with weights $`ab,ac,bc`$ gives

```math
U\sqrt I\ge K=GT\left(\frac{ab+ac+bc}{T}\right)^{3/2}>B.
```

Only the tangent inequality $`2/u\ge 3-u^2`$ at $`u=1`$ is needed.

If a second orbit with the same inertia had all distances arbitrarily large along a sequence, its potential would tend to zero along that sequence. Cauchy's inequality above would imply $`2E_2\ge A`$. Therefore $`I-S`$ would have second derivative at least $`c_0/t`$ at late ordinary times for some $`c_0>0`$. This is impossible for a bounded function with continuous first derivative and isolated exceptional points. Subtract a small positive multiple of $`\log t`$ from its derivative. The result increases locally to the right of each point, hence on the whole tail. The derivative would grow without bound.

The second orbit thus has a bounded pair as well. Its corresponding constant $`A`$ agrees by the first limit. Subtracting the two exterior squared radii $`S`$ and applying the same curvature test forces the $`B`$ constants to agree. Since the two spectator masses are entries of the same triple, equal $`a(T-a)`$ means equal masses. The two remaining distances in each orbit are asymptotic to $`r`$ and $`r/t\to v`$. This distinguishes both types with a bounded pair.

## Three divergent distances

The preceding argument excludes a bounded pair on the other side. Since all three distances of the first motion tend to infinity, its potential tends to zero. Along dates with all three distances of the second motion arbitrarily large, the potential difference must then vanish. It is constant, so the potentials agree on a tail. Every second distance therefore diverges.

Linear lower bounds for all distances are equivalent to $`U=O(1/t)`$. All are sublinear exactly when $`\sqrt I/t\to0`$. In the mixed case $`\sqrt I`$ is bounded below by a positive multiple of $`t`$, and $`tU\to\infty`$. These two facts force just one sublinear pair. For any sufficiently small $`\epsilon>0`$, precisely one distance is eventually less than $`\epsilon t`$. The pair cannot change without an instant with two short distances. Shrinking $`\epsilon`$ proves sublinearity of this same pair.

It remains to identify the spectator in the mixed case. For the sublinear pair set $`x=|X|`$ and $`D=\mu x^2`$. Then $`Ux\to Gbc`$, and

```math
U^2D\longrightarrow G^2\frac{b^3 c^3}{b+c},\qquad D''/(2U)\longrightarrow1.
```

Indeed $`X''=-G(b+c)X/x^3+F`$ where $`F=O(t^{-2})`$. The relative velocity is bounded by total energy. The derivative of $`h=|X'|^2/2-G(b+c)/x`$ is $`X'\cdot F=O(t^{-2})`$. Thus $`h`$ has a limit with error $`O(t^{-1})`$, and $`D''/2=\mu(2h+G(b+c)/x+X\cdot F)`$. A nonzero limit of $`h`$ would contradict $`D=o(t^2)`$. This proves the second limit.

If the first constant were larger on one side, there would be some $`\lambda>1`$ with $`D_1>\lambda D_2`$ eventually. But $`\lambda D_2-D_1`$ would be bounded above with second derivative bounded below by a positive multiple of $`U`$, hence of $`1/t`$. The curvature test excludes this. The function $`b^3 c^3/(b+c)`$ increases strictly in either argument. With a common mass triple the spectator masses coincide.
