# Formal scale calculation

This extract fixes the notation used in the [order-eleven draft](Eleven.md). See also the [earlier proof](../../albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/README.md).

## The two free scales

Use a clock coefficient $a\ne0$ and initial velocity columns $0,Y,X$. The Euclidean squared norm of the three columns has weights $1,r,w$ with $r>0$. The projected acceleration is linear in moments. Index a moment by the exponents $i,j$ of the two edge slopes $\Delta Y/\Delta X$ and $\Delta Z/\Delta X$. Thus the moment for $(0,0)$ is $-lX$ and that for $(1,0)$ is $Z$. The [calculation](../../albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/LineRibbon/Indices.lean) keeps moments of weight $i+2j\le7$, checking coverage whenever the recurrence forms an acceleration.

Write $E_{ij}$ for the coordinate of a moment in direction $E=X,Y,Z$. The [sixth coefficient](../../albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/LineRibbon/Six.lean) requires

$$
24Z_{11}=35Y_{20}.
$$

The next two coefficients give two linear equations in $A=a^2,r,w$. The ninth and tenth give two quadratic equations. The ninth has no $w^2$ term. That distinction saves an unwanted factor in the elimination. Below, the lower-case letters naming coefficients are local to the equations.

$$
\begin{gathered}
sA+br=0,\quad vA+fr+uw=0,\\[2pt]
C=c_0A^2+c_1rA+c_2r^2,\\
L=c_3A+c_4r,\\ C+Lw+c_5w^2=0.
\end{gathered}
$$
