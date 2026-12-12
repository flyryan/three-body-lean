# How many input digits are needed?

[Subject index](README.md#prediction-and-computational-cost) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AA · Predicting positions through close encounters](fast_forecast.md)
* [AE · A clock for the entire motion](entire_clock.md)

</details>

Uniform analytic coverage alone gives little information on sensitivity to the initial conditions. In particular a short time in a fast binary chart can have a very large derivative when written in physical coordinates. We keep the precision accounting in scaled variables.

**Theorem AF.** In Theorem AE, $`O(n+B_i+\log(2+|\xi_*|))`$ places after the point suffice in the initial data for error $`2^{-n}`$, and polynomial bit work suffices with that input precision. The dependence on $`\log(2+|\xi_*|)`$ cannot in general be replaced by a sublinear one at fixed tolerance and bounded initial scales. For the physical-time questions of Theorem AA the corresponding sufficient precision is

```math
          O(n+B_i+\sigma(H))\ \subseteq\ O(n+(1+\Gamma)B).
                                                               \tag{AF1}
```

The same bound holds with any upper bound for the number of large steps plus $`B`$ in place of $`B_i+\sigma(H)`$ for the physical-time questions. Precision here concerns what the input must supply. Internal operations, for example the binomial cancellations, can still need higher precision.

We give the proof for forward times. Write $`m`$ for the number of large steps, counting any last partial step, and $`B`$ as in (AA1). In particular $`m\lesssim1+\sigma(H)`$ by (AE9). We first reduce the count of short pieces, counting a whole compressed block just once. The needed estimate is $`O(m+B)`$. We also bound the number of changes of scale that can be costly even in normalized variables.

## Very fast passages

Keep a selected inner pair until its gap divided by $`R`$ has reached a higher threshold than was used to enter that chart. More precisely, switch from an ordinary comparable step to the hierarchical description below a small fixed threshold, and return to comparable steps above a second threshold at least eight times larger. Use factors of slack so that a return to comparable steps guarantees at least four times the largest possible entrance ratio. Inside the band either description works. Make all upper thresholds small enough for (AA7) and choose the step times so the hierarchy persists throughout each step that uses it. The identity of a pair in this band is unique. The decision for the first step can use the same lower threshold. This modification just changes fixed constants in AA.

Within a moderate step, write $`P=h(0)_+`$ as there. The step needs only boundedly many pieces if $`Pa`$ is bounded, since $`b\asymp a`$ and a short piece then takes time comparable to $`S`$. When $`E_+R`$ is bounded, $`Pa`$ is bounded as well by $`h\le E+U_{\rm out}`$ and $`a\le R_0`$. Here and below bounds on dimensionless quantities can be arbitrarily large fixed constants. The only remaining case has positive energy. By Newtonian scaling use $`E=1`$ for its analysis. When scaled $`R`$ is large a moderate step has $`V\asymp1`$, $`S\asymp R_0`$ and $`a\asymp R_0^{2/3}`$. Indeed $`V^2\le 1+1/R_0+2A(V/R_0)^{2/3}`$. Cases with $`P>1/a`$ then have $`P\ge c R_0^{-2/3}`$. The proof will combine many such steps in the dyadic count.

Choose $`\alpha<\sqrt2`$ sufficiently close to $`\sqrt2`$ and $`R_*`$ sufficiently large, both fixed. In the central portion $`|\dot R|<\alpha`$,

```math
           \ddot R=(2+U-\dot R^2)/R\ge (2-\alpha^2)/R .
```

The derivatives are interpreted by integration through binaries. This portion is a single interval if nonempty, since a downward crossing is impossible at either level. Thus $`\int dt/R`$ there is bounded. Only boundedly many moderate steps entirely with $`R\ge R_*`$ fit in that portion. The cuts at $`R=R_*`$ cost at most two straddling steps by convexity of $`I`$. The cuts at $`\dot R=\pm\alpha`$ also cost at most two. Each straddling or central moderate step with large $`R`$ can be charged $`O(B)`$ pieces separately, by AA.

We record why the two remaining outer portions have few changes of pair. On an outgoing portion $`R\ge R_*`$, $`\dot R\ge\alpha`$, suppose at some time all gaps satisfy $`r_{ij}\ge dR`$ for a fixed $`d>0`$. From that time onwards their ratios to $`R`$ stay above $`d/2`$, for the above choices of $`\alpha,R_*`$. To prove this put $`X`$ for the unit-mass-metric coordinates with norm $`R`$, and use the centered equations. At this time,

```math
    \left\|\dot X-\dot R X/R\right\|^2
           =2+2U-\dot R^2\le 2-\alpha^2+C_d/R .
```

Fix this initial ray direction $`Y=X/R`$ and consider the line $`(R+s\dot R)Y`$ for elapsed time $`s\ge0`$, with $`R,\dot R`$ frozen at the test time. While the true solution differs from it by at most $`\epsilon(R+s\dot R)`$, all its gaps are at least $`(3d/4)(R+s\dot R)`$ for small enough fixed $`\epsilon`$. The acceleration is then at most $`C_d'/(R+s\dot R)^2`$. Hence the distance from the line is at most

```math
           s\big(\sqrt{2-\alpha^2+C_d/R}+C_d'/(\alpha R)\big).
```

This improves the allowed deviation strictly, preserves the stated gap ratios, and proves the claim by continuation. We take $`d`$ to be the smallest return ratio for leaving the hierarchy. Time reversal gives the corresponding assertion in the incoming portion. Thus each outer portion has at most one consecutive run of whole hierarchical steps, up to the steps crossing its ends. Two such runs would include an intervening return with all gaps large, and a small entrance on each side. For the **incoming** portion use the earlier entrance and reverse the large-gap assertion. Steps possibly entering the portion already selected can add at most one extra run. This also bounds the number of changes between comparable and hierarchical coordinates at large $`R`$. In the central portion each comparable step takes time comparable to $`R`$, so only boundedly many switches occur there too.

On each run of the same hierarchical pair in an outgoing portion, (AA7) and the inner kinetic bound give

```math
       |\dot h|\lesssim ( \sqrt{|x|}+|x| )/R^3\lesssim 1/R^2 .
```

The variation after any time $`t_0`$ of this run is at most $`C/R(t_0)`$, since $`\dot R\ge\alpha`$. Use the first moderate step with $`P_0=h(t_0)>1/a`$ in that run. We have $`P_0\ge c R(t_0)^{-2/3}`$ and thus $`P_0/2\le h\le 2P_0`$ for the whole remainder, by increasing $`R_*`$ if necessary. In the incoming portion take the **last** such step and the preceding interval. Include that last step itself, using (AA8) on it for the same comparison. All the selected steps with $`P>1/a`$ on the run therefore have $`b\asymp1/P_0`$. Throughout their intervening interval $`(|x|^2)''\gtrsim P_0`$ by (AA10), including intervening steps of other sizes. The dyadic count of AA now applies once to this entire interval. For each gap range $`[d_1,2d_1]`$ the uncapped ordinary steps charged there start within time $`O(d_1/\sqrt{P_0})`$ of one another and each consumes at least a constant times that length. Binary steps start in a single interval of length $`O(P_0^{-3/2})`$ and have that minimum time scale. Capped steps cost $`O(m)`$ altogether. There are $`O(B)`$ relevant dyadic ranges. This last count is invariant under the use of $`E=1`$, since it concerns ratios $`R/b`$ bounded in the original units. We have proved the claimed $`O(m+B)`$ estimate.

## Keeping the scales across steps

Use the normalized variables of AA, keeping the same inner and outer vectors while a hierarchy lasts. Ordinary inner steps use their initial **gap** to scale position and $`1/\sqrt b`$ to scale velocity. A binary step uses $`u,w,bh`$. Comparable steps use $`R_0,V`$. At each real solution we hold every step choice and numerical normalization fixed on its neighborhood. All choices have the overlap margins of AA. We check the following two assertions.

* Successive maps in these normalized variables, including conversions, have derivatives bounded by a fixed constant on fixed-size neighborhoods, with at most a bounded number of exceptions. Those exceptions have derivative $`2^{O(B)}`$ on neighborhoods of size $`2^{-O(B)}`$.
* Parameter dependence has bound $`2^{O(B)}`$ at each piece. Its errors are **added** at that piece, since the masses, $`G`$ and fixed integrals are unchanging inputs.

On a single ordinary or binary piece the first assertion is just the analytic neighborhood estimate in AA. On a long block use (AA12) and (AA13) on the smaller polydisc, giving a derivative bound independent of the number of cycles. Fixed-parameter derivatives also suffice in this assertion. The second assertion follows from (AA14)'s local argument, or from the identity of the unperturbed period map also for nearby masses. Neither clock is fed back into the state. Their output increments may use derivatives $`2^{O(B)}`$ on every piece. The same holds for intermediate physical readouts.

Here are details of the conversions in the first assertion.

* Inside a moderate step, ordinary gap scales at consecutive centers stay comparable by the short step choice. At a change to or from (AA9), the gap is comparable to $`b`$. Use the overlapping tests of AA. The Hopf section with larger denominator then has uniformly bounded derivatives in these units, as do $`w=L(u)^t\dot x/2`$ and the energy computed from the inner variables at this overlap. The inverse projection at a switch uses $`|u|^2`$ bounded away from zero. Remain in the lift through any smaller gap.
* At a large-step boundary with the same pair, $`R_0,V`$ change by bounded factors by (AA3) and (AE9), and so do $`a`$ and the moderate values of $`b`$ if both are moderate. For the latter use (AA8), $`a\le R_0`$ and $`1/b=1/a+h(0)_+`$. Two strongly bound steps have comparable $`b`$ by the same energy estimate. If the type changes, the negative energy is of order $`1/a`$ up to fixed factors at the strongly bound start, by (AA8) and the two transition tests. Then both values of $`b`$ are comparable to $`a`$, and the real gap at the transition is at most $`C b`$ by binding. Comparing the two inner charts is now a bounded change of units, possibly with a regular overlap as in the preceding item. In a lift-to-lift change keep the inner energy, multiplying it by the appropriate scale ratio. There is no subtraction of two large exterior energies in the propagated state. An exterior formula can still be used in a **branch test** to decide scales to absolute error $`2^{-C B}`$.
* At a switch between comparable and hierarchical coordinates the real gaps are comparable to $`R`$ with fixed constants, by the two thresholds and small displacements in AA. If $`E_+ R`$ is bounded then $`V^2\asymp1/R`$, $`b\asymp R`$ there by (AA6) and the bounded local kinetic energy in these units. All coordinate changes have bounded derivatives. If $`E_+ R`$ is large we allow the general bound $`2^{O(B)}`$ from AA for this switch. The outer-portion and central-portion argument proves that the number of these switches is bounded. This applies also to steps touching a cut, since radii stay comparable over a full step. Initialization uses just one further such allowance.

These estimates are uniform through changes of the selected pair. Fix any sufficiently small absolute working error $`2^{-p}`$ in each normalized local map and in each input parameter. Propagating through $`O(m+B)`$ bounded factors and a bounded number of $`2^{O(B)}`$ factors costs at most

```math
                           2^{C(m+B)-p}.                        \tag{AF2}
```

This includes the sum of fresh errors and the accumulations for clock and physical readouts. It follows by induction on the actual maps, using the derivative bounds on the stated neighborhoods. At any step a further $`O(B)`$ bits suffice to place a branch test on one overlapping side using a dyadic estimate. The same choices are then valid on the whole input neighborhood used in the induction. For a physical-time query the cubic clock estimate requires $`p=O(n+m+B)`$ with a sufficiently large constant. For a $`\xi`$ query use the bounded band of Theorem AE, adding $`O(\log(2+|\xi_*|))`$ bits. Initial and coefficient data to that precision suffice. All compressed integrations can still be made at dyadic centers with higher internal precision as in AA. In particular the binomial weights do not multiply (AF2).

If the scales are unknown, double a cap for $`m+B`$, enforcing the current dynamic range, count and local error tests as in AA. Include caps for the total pieces and the exceptional changes. This gives the stated precision even when the realized number of steps is much smaller than the upper bound from (AA5). For $`\xi`$ one may use (AE4) directly. A further consequence of this proof is a uniform perturbation bound. The same chosen pieces and local estimates hold on the input balls of radius $`2^{-C(n+B_i+\sigma(H))}`$, with an extension margin at $`H`$. Their physical positions are within $`2^{-n}`$ on the full interval. All such bounds concern strict prefixes, so there is no assumption of continuity through a total collision.

For sharpness with parameter $`\xi`$ use the unstable perturbations of the circular Euler orbit in Theorem AA. The two initial states at duration $`H`$ are $`O(e^{-cH})`$ apart, and have uniformly bounded scales along those arcs. Use the $`\xi`$ reading at the perturbed endpoint, or its nearest integer. On the compact portion of phase space used there, $`d\eta/dt`$ and $`d\sigma/dt`$ are bounded above and below by strictly positive constants, so the bit length of this reading is comparable to $`H`$. Rounding the reading changes physical time on the perturbed solution by $`O(e^{-c'H})`$, by the $`\cosh\sigma`$ term, using a small continuation at the endpoint if needed. The reference distances are constant at every reading. A fixed positive distance discrepancy therefore persists. The same pair of indistinguishable initial names as in AA proves the lower bound. $`\square`$
