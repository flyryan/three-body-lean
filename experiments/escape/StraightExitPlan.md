# Distinct collinear velocities at infinity

> **Experimental.** This is an earlier proposed argument. The [later sources](Steps.md) still need an independent check. In particular the full conclusion suggested here does not follow from the separate rank calculation alone.

**Working argument, 21 December 2026.** The formal argument for nonequilateral noncollinear velocities is a dependency. The calculations below are new and the connection to the trajectory is pending.

## Target

Let the bodies of masses $a,b,c>0$ have distinct limiting velocity points on a line, in the order $1,2,3$. Suppose the limiting diagram is not central. The proposed result is the whole energy and angular momentum shell for a spatial motion, or the whole corresponding plane slice for a planar motion, as the smallest preserved family algebraic on the physical energy. The exception is motion on one fixed line. This would exclude generically finite velocity sets for a prime such family containing a motion in the indicated class. It would also exclude a finite velocity set at more than one ordinary date even without primality. Central diagrams and bounded motion remain separate.

Write the consecutive velocities as $xe,ye$ for a unit vector $e$ and $x,y>0$. Put $z=x+y$ and orient AC as AB + BC. Use

```math
 d=(x,y,z),\qquad L=\begin{pmatrix}
 a+b&-c&c\\-a&b+c&a\\b&b&a+c
 \end{pmatrix}.
```

The free line has edge positions $d_i(s+\alpha_i)e$ with intercept $\delta A(v)$ at positive $\delta$, where $A$ is the unit-coupling acceleration. Thus $z\alpha_3=x\alpha_1+y\alpha_2$. Noncentrality says $\Delta=\alpha_2-\alpha_1\ne0$, so the three poles are distinct. The signs of $\Delta$ and of the individual shifts need no restriction. The expressions below omit the common positive coupling or its square.

## The first projection

In a small neighborhood the third speed is distinct from each of the first two. Any noncollinear terminal diagram there on a thin launch would force equality of the first two speeds and equality $a=c$ by the two-window result. This is impossible near the specified diagram. If $x=y$ and $a=c$, it would already be central. Thus every such launch has collinear terminal velocities, with the same order. In the fixed plane case the launch must be restricted to that plane. In the spatial case it must still span space. Here thin means that the relevant slice is not contained in the hull.

Let $p_i$ denote any scalar projection of the intercept onto a unit direction orthogonal to $e$, with $p_3=p_1+p_2$. Differentiating a component of $V_1\times V_2$ at $v$ gives, up to choice of sign, the reading $yP_1-xP_2$ in this direction. The auxiliary trajectory can use rotation by $\pi$ about $e$, so every fixed terminal value has zero cross product. The comparison in [TwinIntegral](../../papers/escape/proof/TwinIntegralFinal.lean) then gives an algebraic primitive of the projected intercept derivative of $-DU[U]$.

One detail in carrying out this comparison is the velocity-pole condition for a spatial launch. [OpenPlanes.same](../../papers/escape/proof/OpenPlanesMirror.lean) already transports the complete system of fixed normals. The remaining condition is that the **instantaneous** velocities at each displaced launch have nonzero cross product. At the same $\lambda$ compare with the auxiliary motion whose scaled intercept is exactly $\delta A(v)$, hence whose velocities are parallel to $e$. The position difference divided by $\lambda$ tends to the original intercept. The difference of the two corrected velocity remainders tends to zero. Thus the velocity difference divided by $\lambda^2$ tends to $D_bU$. Project the resulting cross product. Its coefficient is, up to sign,

```math
 \sum_i \frac{w_i p_i}{2d_i^3(s+\alpha_i)^2},\qquad
 w=(y,-x,0)L=(az+by,-cz-bx,cy-ax).
```

If a transverse projection is nonzero, a double pole at the first or second edge survives. This rational function is nonzero for every sufficiently large $s$. That suffices for the mode condition, first choosing $s$, then all sufficiently small $\lambda>0$ at that $s$. With all transverse projections zero, the velocity and intercept lie on a single line, so the reflection criterion gives a fixed line for the motion.

## Three pair interactions

Put $T_i=s+\alpha_i$. The longitudinal impulse and the transverse first variation on the radial line are

```math
 U_i=\sum_j \frac{L_{ij}}{d_j^2T_j}e,\qquad
 (D_bU)_i^\perp=\sum_j\frac{L_{ij}p_j}{2d_j^3 T_j^2}.
```

Differentiate the projected $DU[U]$ at the straight line. The transverse coefficient is

```math
 \sum_{i,j}\frac{w_i L_{ij}}{d_i^3d_j^3}
 \left(\frac{p_j}{4T_i^2 T_j^2}-\frac{p_i d_j}{d_i T_i^3 T_j}\right).
```

The longitudinal part of the intercept drops out of this transverse reading by reflection. For a cyclic ordered pair $ij$ put

```math
 N_{ij}=w_iL_{ij}(p_j/2+p_i d_j/d_i)+w_j L_{ji}(p_i/2+p_j d_i/d_j).
```

The two interactions together contribute $-N_{ij}/[d_i d_j(\alpha_j-\alpha_i)]^3$ to the residue at $T_i=0$, and the negative at $T_j=0$. Diagonal terms are pure fourth poles. The three signed denominators before cubing are $xy\Delta,-xy\Delta,-xy\Delta$. Vanishing of both residues gives $N_{12}+N_{23}=N_{12}+N_{31}=0$. With

```math
 A=c(az+by),\qquad B=a(cz+bx),\qquad t=(Ay+Bx)/z
```

we have $bw_3=A-B$. The two equations have coefficient matrix

```math
 \begin{pmatrix}-ty/x&t-3B\\3A-t&tx/y\end{pmatrix},\qquad
 \det=9AB-3(A+B)t .
```

For fixed positive masses this permits only finitely many slopes $x/y$ when the transverse intercept is nonzero. Indeed the cleared homogeneous polynomial takes a positive value at $x=c,y=a$, where $A=B=t$. We only need isolation at the slope of the given motion.

The angular component is proportional to $Bp_1+Ap_2$. If that component is zero for a nonzero pair, the two rows annihilate $(A,-B)$. Using $t=3AB/(A+B)$ gives $B^2x=A^2y$, hence $AB(x+y)=B^2 x=A^2 y$, impossible. Consequently the angular vector of the original motion is nonzero. All other launches in this physical hull have the same nonzero vector. None can be on a fixed line. This matters when transferring the first test to all nearby launches, even ones not known to approximate the original transverse intercept. Spatial launches with a nonzero transverse vector would in fact already be excluded by the nonzero rank of the matrix.

## The second projection

The preceding conclusions apply to every sufficiently close terminal vector of every selected launch in the same hull. All remain noncentral, since the unequal acceleration factors persist. Their speed ratio must hence agree with the reference ratio. A Cartesian quadratic reading which is zero on this locus has differential equal to the projection $yP_1-xP_2$ **along** $e$. For example take $(y^2|V_1|^2-x^2|V_2|^2)/(2xy)$. The unpaired sampling argument now forces an algebraic primitive of the projected $-DU[U]$ itself. The velocity-pole requirement in the spatial case is the one already checked for the original launch.

The longitudinal derivative of the unit edge impulse is $-1/(d_i^3 T_i^2)$. The projected expression is

```math
 \sum_{i,j} \frac{w_i L_{ij}}{d_i^3d_j^2 T_i^2 T_j}.
```

The contributions of the two ordered terms of a pair $ij$ at the pole $T_i=0$ are

```math
 \frac{-w_i L_{ij}d_j+w_jL_{ji}d_i}{d_i^3d_j^3(\alpha_j-\alpha_i)^2}.
```

The numerator for each cyclic pair is $Ay+Bx>0$. The three cyclic contributions, in units $1/(x^3y^3\Delta^2)$, are $(Ay+Bx)$ times $1,x/z,y/z$. In particular the first residue after subtraction is $x(Ay+Bx)/z>0$, contradicting the primitive. The residue test can use rational partial fractions at real points and a trace down from a finite algebraic extension. There is no choice of radical signs on these radial edges.

## Computation and scope

The [finite-field trial](Computations.md#three-distinct-poles) compares all six residues against a separate closed-form calculation. An earlier handwritten longitudinal expression used one additional inverse gap, which changes the residues. The trial includes this error as a negative control. The calculation only tests the algebra. The neighborhood argument, the two sampling transfers and the angular implication are additional proof obligations.
