# Equal exterior gaps at half shear

> **Experimental.** The sign calculations and their transfer to every physical branch are incomplete. [Scope and evidence](README.md#half-shear).

The argument below is an exact symbolic test. Its connection to the full physical hypotheses and its arithmetic are still to be proved in Lean. It concerns only the nonzero choice of shear. The [zero-shear case](README.md#zero-shear) remains separate.

## The central mass family

Take $r>0$ and work modulo common translations with

$$
\begin{gathered}
 X=(0,1,1+r,2+r),\\
 Y=(0,e,1+e,1),\\ E=(0,1,1,0).
\end{gathered}
$$

For a column $W$ write $\Delta_i=W_{i+1}-W_i$ and put

$$
\begin{aligned}
 K&=(\Delta_0+\Delta_2)/2,\\
 J&=\Delta_1-rK,\\
 I&=(\Delta_0-\Delta_2)/2,\qquad P=I-eJ.
\end{aligned}
$$

These give $W=KX+JY+PE$ modulo constants. A transverse column independent of $X$ has either $J\ne0$, in which case scaling and a pitch change give $Y$ with $e=I/J$, or $J=0$, in which case the representative is $E$.

Let $\mu$ be the mass vector after normalizing the contraction rate to one at the sites $X$. Thus at the sites $2X$ of the library with contraction rate $\ell>0$ the masses are $8\ell\mu$. Define $[T^i Z^j]$ by adding, on each edge $a<b$,

$$
\tfrac{1}{(X_b-X_a)^2}
\left(\frac{T_b-T_a}{X_b-X_a}\right)^i
\left(\frac{Z_b-Z_a}{X_b-X_a}\right)^j
$$

times $\mu_b$ to entry $a$ and times $-\mu_a$ to entry $b$. The central equation is $[1]=(1+r/2+h)\mathbf1-X$. The skew force matrix has positive Pfaffian

$$
 1-(1+r)^{-4}+r^{-2}(2+r)^{-2}.
$$

Inverting it gives $\mu=C+hB$. Reversal fixes $C$ and negates $B$, so unequal masses under reversal mean $h\ne0$. Positivity of the sum of the outer masses gives

$$
\begin{aligned}
 M&=2+5r+4r^2\\
  &\quad-r^3-2r^4-r^5>0.
\end{aligned}
$$

Hence $r<3/2$, also a consequence of the [central spacing bound](../../albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/README.md).

## The transverse eigenline

At nonzero half shear the eigenline equation reads $P([Y])=0$. Set

$$
\begin{aligned}
 L&=r^4+8r^3+25r^2+34r+17,\\
 U&=r^8+10r^7+42r^6+100r^5\\
  &\quad+157r^4+183r^3+164r^2\\
  &\quad+96r+24,\\
 V&=6r^5+30r^4+57r^3\\
  &\quad+54r^2+28r+7,\\
 D&=r^2 e^2 U-V .
\end{aligned}
$$

On clearing positive factors the equation becomes

$$
 2hD=-reLM .
$$

Its quadratic homogeneous part in the transverse direction excludes $J=0$ since $2hr^2U\ne0$. It also excludes $e=0$ and $D=0$. Reversal changes $(h,e)$ to $(-h,-e)$. For $e>0$ the signs of $\mu_2,\mu_3$ respectively are the signs of

$$
 \frac{(r+2)e-1}{D},\qquad\frac{re-1}{D}.
$$

Applying the same argument to the reversed masses for $e<0$ leaves only two ranges,

$$
\begin{aligned}
 (r+2)^2e^2&<1,\qquad D<0,\\
 r^2e^2&>1,\qquad D>0 .
\end{aligned}
$$

The first is called the small range below. Both boundaries would make a mass zero. In either range $s=-P([Y^2])\ne0$. Its numerator after cancellation factors, up to a positive factor depending only on $r$, as

$$
 e(r^2e^2-1)((r+2)^2 e^2-1).
$$

Use the basis $2X,2(Y-eX),2s(E-X)$ with the first two entries equal to zero on both transverse columns. The determinant of their last two entries is $-8s$. With masses $8\mu$, the moments in this basis have exactly the normalization used in the volume recurrence.

## Only three nontrivial volume equations

Let $a$ be the nonzero signed clock after rescaling so the first axial perturbation is the second basis vector and the transverse shear has absolute value $1/2$. The two transverse components in the determinant are divided by their amplitudes. Thus the coefficients in the squared edge norm are $1,4,w$ with $w>0$. Write $V_i$ for the resulting determinant coefficients.

Solve $V_6=0$ for the pitch, then $V_7=0$ for $w$. The resulting width and the next required equation are

$$
\begin{aligned}
 w&=C_0+B_1 a+A_2 a^2,\\
 0&=V_8/a=d+j a+f a^2+k a^3.
\end{aligned}
$$

All seven coefficients are rational functions of $r,e^2$. The pitch shifts if we use $X,Y,sE$ as coordinates instead, but the seven coefficients do not change.

In the large range for all $0<r<3/2$, and in the small range for $3/7\le r<3/2$, the sign tests give

$$
 C_0<0,\qquad 4A_2 C_0-B_1^2>0.
$$

The width is then strictly negative. In the remaining small range $0<r<3/7$ let $b=1/(6r)$. Here the tests give

$$
\begin{gathered}
 C_0<0,\quad B_1<0,\quad C_0-B_1 b<0,\\
 C_0-B_1 b+A_2 b^2<0,\\
 d<0,\quad j<0,\quad f<0,\\
 d+j b+f b^2+k b^3>0.
\end{gathered}
$$

If $|a|\le b$, bound the linear term by $-B_1 b$ and the quadratic term by $\max(0,A_2b^2)$. This contradicts $w>0$. If $|a|\ge b$, dividing the cubic by $a^3$ gives the positive lower bound $k+f/b+j/b^2+d/b^3$, contradicting $V_8=0$. The signed clock may be negative.

## Reproducing the sign tests

The private scripts in `review/mirror-site-probes` use exact bivariate rational arithmetic. `positive.py` solves the force equations. `coherent.py` repeats the calculation in the basis with first edge zero on the transverse columns. `signs.py` tests the resulting inequalities from `span_test.py`. No roots or floating point tolerances are used.

For an interval $\alpha<r<\beta$ write $r=(\alpha+\beta z)/(1+z)$ with $z>0$. Use $y>0$ and substitute

$$
\begin{aligned}
 e^2&=\frac{y}{(1+y)(r+2)^2},\quad\text{small range},\\
 e^2&=\frac{1+y}{y r^2},\quad\text{large range}.
\end{aligned}
$$

Clear the positive denominators in each numerator and denominator separately. Test the signs of the coefficients in $z,y$. For the second sign in the small range with $r\ge3/7$, first extract powers of $M$ from the successive coefficients in $y$. The exponents are $0,0,1,2$ in the numerator and $0,1,2$ in the denominator. The remaining factors have positive coefficients after the substitution for $r$. Evaluating the coefficient tests also at $z=0$ covers $r=3/7$.

An additional [check](Computation.md#half-shear) solves the three relative force equations and the eigenline equation simultaneously, directly in the particle masses. It computes the inverse cube series by squaring it and multiplying by the cube of the squared edge norm. The relative determinant from those absolute accelerations agrees through order eight on 576 inputs. There are 106 positive mass diagrams and 38 signed controls, each at four clock values. The 288 altered pitches and heights produce the expected changes in the sixth and seventh rows. The same test of 72 exceptional directions recovers paired masses or a zero mass.

## Clearing the signs before evaluating them in Lean

Let $\Omega$ denote the positive polynomial

$$
 \begin{aligned}
  \Omega={}&r^8+8r^7+26r^6+44r^5\\
  &+41r^4+20r^3+6r^2+4r+1 .
 \end{aligned}
$$

Set $N=(r+2)\Omega D$ and

$$
 \begin{aligned}
 Q={}&32+112r+176r^2\\
  &\quad+145r^3+60r^4+10r^5,\\
 B={}&r(r+1)(r+2)(r^2+3r+3)Q .
 \end{aligned}
$$

The normalization $t=Ba/N$ changes the width polynomial to $1200B^2w=c_0+c_1t+c_2t^2$ and the obstruction to $1512000B^3 V_8/a=g_0+g_1t+g_2t^2+g_3t^3$, with all seven new coefficients in $\mathbb Z[r,e]$. Their coefficient formulas are in [Forms.lean](LineSeal/Forms.lean). The threshold in the small range becomes $|t|(-6rN)=B$ since $N<0$ there. This sign change is important for the three odd coefficients.

Use nonnegative integers $a_{ij}$. For each test, [the generator](seal.py) produces an integer identity of the following form. If the interval for $r$ has endpoints $a/b,c/d$, put $x=br-a,\ y=c-dr$. Let $v=(r+2)^2e^2,\ w_0=1-v$ in the small range, or $v=r^2 e^2-1,\ w_0=1$ in the large range. After multiplication by a positive integer and a power of $r+2$ or $r$, a sign test is

$$
 \sum_{j=0}^m M^{k_j}v^j w_0^{m-j}
 \sum_{i=0}^{n_j} a_{ij}x^i y^{n_j-i}.
$$

[The positivity lemma](LineSeal/Cone.lean) checks existence of a positive term, with a separate test for the boundary $x=0$. [The equality test](LineSeal/Double.lean) applies two successive height bounds for integer polynomials. It can reject a true equality if a bound is too small. A successful verification proves polynomial equality independently of the generator.
