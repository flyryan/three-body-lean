# Research drafts by subject

[Project](../../README.md) · [Lean proof index](../ProofIndex.md) · [Run the calculations](../../checks/README.md) · [Open questions](../ResearchMap.md)

These notes give the mathematical arguments behind the summaries. **Their full claims have not been checked in Lean.** A label such as *Theorem AV* identifies a statement within the drafts. The [Lean proof index](../ProofIndex.md) identifies the specific results covered by formal proofs.

Choose a question for a short explanation of the claims and the evidence.

* [Why does the same triangle have three, two or one ways to collapse?](../CollisionCounts.md)
* [Which orbits repeat when the total angular momentum is zero?](../PeriodicMotion.md)
* [Which motions through two-body collisions does Lean cover?](../Spatial.md)
* [Can one series give positions throughout that motion?](../Series.md)
* [What can the solver predict, and how long might it take?](../Motion.md)
* [What changes if the measurements are uncertain?](../Uncertainty.md)
* [Can the bodies line up in a prescribed order?](../LineupSequences.md)
* [Can a triangle stay almost symmetric forever?](../AlmostSymmetric.md)
* [How many starting velocities lead to collapse?](../NegativeEnergy.md)
* [How far ahead can we predict the motion?](../Prediction.md)
* [How much can we infer from a single measurement over time?](../SizeRecords.md)

The [calculation guide](../../checks/README.md) lists every included replay and its limits. Some technical notes also describe experiments from the larger research project. Filenames in plain text identify material outside this repository.

## Contents

* [Collapse at different energies](#collapse-at-different-energies)
* [Periodic motion and lineups](#periodic-motion-and-lineups)
* [Computing the motion of a triangle](#computing-the-motion-of-a-triangle)
* [Uncertainty and probability](#uncertainty-and-probability)
* [Exact lineups and close approaches](#exact-lineups-and-close-approaches)
* [Negative energy and collapse times](#negative-energy-and-collapse-times)
* [Prediction and computational cost](#prediction-and-computational-cost)
* [Reading the motion from its size](#reading-the-motion-from-its-size)
* [Escape and long-term predictions](#escape-and-long-term-predictions)
* [Starting velocities and first lineups](#starting-velocities-and-first-lineups)
* [Earlier lineups and exact decisions](#earlier-lineups-and-exact-decisions)
* [The seven-pass experiment and its methods](#the-seven-pass-experiment-and-its-methods)
* [Background for the size calculations](#background-for-the-size-calculations)

## Collapse at different energies

* [CF · When three collapse velocities become one](first_lobe.md) — An explicit triangle, a critical energy and a count that includes earlier lineups.
* [CB · Which energies need separate treatment?](exceptional_energies.md) — Isolating possible changes in the number of collapse velocities for one specified triangle.
* [CC · Counting all launches over a bounded energy range](energy_diagram.md) — The extra information needed to distinguish a true merger from two nearby launches.
* [CE · Extending the count to all nonnegative energies](all_energies.md) — A finite number of rounds of exact comparisons, with no claim that the number of comparisons is small.
* [BR · Finitely many velocities near zero energy](isolated_velocities.md) — The deadline restriction for negative energy matters.

## Periodic motion and lineups

* [BA · Repeating orbits at zero angular momentum](zero_momentum_words.md) — Which patterns remain after canceling consecutive matching crossings in pairs?
* [BB · Six possible directions after a near miss](six_exits.md) — Changing only the velocities while holding the energy and angular momentum at zero.
* [BC · Orbits that return in a fixed frame](full_braids.md) — Closing a loop of labeled configurations with small nonzero angular momentum of either sign.
* [AZ · Prescribed lineups with a minimum separation](word_clearance.md) — Two sets of masses and a common lower bound on every pair distance.

## Computing the motion of a triangle

* [BH · Minimum separation during a direct fall](direct_scales.md) — Distance and relative speed bounds away from the endpoints.
* [BJ · How much work to find a direct collapse?](polynomial_collapse.md) — Bit costs for rational data and the separate minimization problem with a prescribed endpoint.
* [BL · An error bound throughout a fall](direct_history.md) — Following the three positions all the way to total collision.
* [BM · How far can we compute before a lineup?](regular_windows.md) — A bound for zero angular momentum with no intervening alignment.
* [BO · Finding a motion between prescribed triangles](two_triangles.md) — Computing the path from the two sets of edge measurements and a duration.
* [BP · Checking a calculated path between two triangles](triangle_arc.md) — Bounding the error for the entire arc.
* [BQ · Checking a path in physical time](cartesian_steps.md) — Propagating position and velocity error in Cartesian coordinates.
* [BE · A prediction algorithm with error bounds](prediction.md) — Positions at two-body collisions, ordinary velocities and extrema over a time interval.
* [BF · Counting strict close approaches](encounter_count.md) — How the finite search depends on separation from borderline cases.
* [BG · Counting visits for all future time](all_time_count.md) — How the answer depends on which questions about an infinite input a computer can decide.
* [BD · The cost of repeated close passes](repeated_precision.md) — Dependence on angular momentum and the number of returns.
* [BS · Prediction with very different masses](mass_scales.md) — How the two smaller masses enter the cost bound.
* [BT · When a light body needs exceptional precision](light_scattering.md) — The number of input digits required by a family of scattering examples.

## Uncertainty and probability

* [CD · How close is a starting state to a failed prediction?](condition_distance.md) — Measuring the distance to initial conditions that collapse by a deadline.
* [BV · Searching a whole range of initial states](uniform_prediction.md) — Approximating closest approach to total collision across a bounded family.
* [BW · A forecast for a region of starting data](family_positions.md) — Position estimates with a guaranteed margin and modified outputs without one.
* [BX · Changing only the starting velocities](endpoint_phase.md) — Limiting positions at the original collapse time near a regular launch.
* [BY · Sensitivity where two launches merge](merging_endpoint.md) — Unbounded error at a fixed time and energy, including scalene examples.
* [BZ · Sensitivity with zero angular momentum](zero_deadline.md) — Three mass choices and a change in the limiting size.
* [CA · Large errors without any collisions on nearby paths](ordinary_deadline.md) — A fixed experiment with masses 1, 1 and 10.
* [CG · Integrating over uncertain inputs](volume.md) — Volume estimates for regions defined by polynomial inequalities.
* [CH · Probabilities for one observation](phase_law.md) — Approximating the distribution of positions and velocities at a specified instant.
* [CI · What is the chance of ever entering a region during a time interval?](visit_law.md) — Visit probabilities and the order of encounters.
* [CJ · A hard counting problem in a short time interval](visit_counting.md) — Why computing the chance of a visit can require much more work than a single observation.
* [CK · An exact experiment with 36 observations](clock_experiment.md) — Using a fast pair and a distant body to count the solutions to a logical test.

## Exact lineups and close approaches

* [AV · Can every prescribed sequence of lineups occur?](exact_syzygies.md) — Matching one crossing at a time, keeping the joins free of extra crossings and fixing the starting triangle.
* [AW · Prescribed lineups from one fixed triangle](exact_words_check.md) — A computer-assisted argument for two choices of masses and angular momentum.
* [AU · Limits of close passes with small angular momentum](spin_matching.md) — Which outgoing motions can approach the same incoming collision at fixed energy and orientation?
* [AR · Rotation at zero angular momentum](geometric_phase.md) — How two choices near an equilateral shape can change a later direction in space.
* [AD · Near misses and the pair left behind](near_miss_law.md) — Probabilities near a regular collapse velocity and the energy of the surviving pair.
* [AM · Sensitivity at closest approach](turn_regularity.md) — How errors in the initial data affect the smallest size, its time and the positions.
* [AN · Probabilities when collapse velocities merge](singular_tails.md) — The proposed probability laws include exceptional starting triangles.
* [AT · Work bounds for uncertain starting data](forecast_probability.md) — A probability bound for a specified distribution, including planar motion with zero angular momentum.

## Negative energy and collapse times

* [NC · An interval with exactly two direct launches](negative_count.md) — A [Lean proof](../TwoLaunches.md) checks the count and time bounds. The draft also studies derivatives and computation.
* [AO · The energy curve of direct collapse](direct_fold.md) — Two geometric tests for when the curve has one minimum. Includes a triangle with unequal masses and sides.
* [AP · Counting all launches by a deadline](prompt_collapse.md) — Conditions that also exclude extra routes with earlier lineups or two-body collisions.
* [AQ · Later collapses and accumulation of velocities](negative_atlas.md) — What can be enumerated for typical triangles and how the possible velocities cluster as the deadline grows.

## Prediction and computational cost

* [AA · Predicting positions through close encounters](fast_forecast.md) — How the proposed cost depends on energy, elapsed time, accuracy and proximity to total collapse.
* [AB · Finding a distant encounter by its index](cycle_jump.md) — Two examples with a tight pair and a distant third body. The count uses a series expansion.
* [AC · Counting encounters without listing each one](compressed_events.md) — Conditions on isolated minima, endpoints and the distance cutoff.
* [AE · A clock for the entire motion](entire_clock.md) — One parameter through two-body collisions, with total collapse as a limiting endpoint.
* [AF · How many input digits are needed?](linear_precision.md) — Precision of the starting data and the cost of operations inside the solver.
* [AG · Following the smallest size reached so far](closest_record.md) — Weighted position estimates at every energy and ordinary positions through closest approach at nonnegative energy.
* [AL · Measuring work by the size of the system](intrinsic_length.md) — A second clock that accounts for the time spent close to triple collapse.
* [Examples of the prediction methods](forecast_tests.md) — Checks at a two-body collision, near total collapse and during escape. Only parts of the proposed algorithms are implemented.

## Reading the motion from its size

* [AX · Prescribed size readings on a fixed clock](inertia_alphabet.md) — Can the starting velocities set a sequence of readings at times 1, 7, 13 and so on?
* [Known masses at an ordinary instant](generic_inertia.md) — How many derivatives might identify the whole relative state, including alternatives far from it?
* [Unknown masses at an ordinary instant](mass_inertia.md) — The proposed derivative counts when the masses and the motion must be recovered together.
* [Three distinct escape velocities](hyperbolic_inertia.md) — Recovery from a size history when the limiting velocity triangle or line is not a central configuration.
* [Reconstructing escape data](escape_computation.md) — An inverse calculation for selected rational inputs and a convergent series far from the starting time.
* [Y · Size histories that end in total collision](collapse_inertia.md) — For known masses, identifying an entire relative motion from an exact record if it reaches total collision.
* [Z · Unknown masses at a changing collapse](collapse_masses.md) — A proposed uniqueness argument when the shape changes and the record has a physical time and length scale.
* [BI · What a two-body collision reveals](binary_identification.md) — Candidate states from a series in the signed cube root of time, with or without the masses.
* [BU · The degree-20 test for a known-mass binary](binary_uniqueness.md) — Elimination of a sign ambiguity and an example where degree 19 leaves two possibilities.

## Escape and long-term predictions

* [AY · Almost isosceles motion with an escaping body](near_isosceles.md) — The [family theorem is checked in Lean](../AlmostSymmetric.md#why-a-whole-neighborhood-works). The [specific rational launch](../AlmostSymmetric.md#an-example-with-exact-starting-data) has separate numerical evidence. Bounded motion remains a separate problem.
* [W · Sending a target to infinity](distant_targets.md) — What happens to the best launch as the destination recedes at positive energy?
* [Computing a launch for a distant target](distant_computation.md) — The case in which the separation of two bodies has a finite limit.
* [X · A second mass threshold at zero energy](zero_boundary.md) — Why the set of limiting launch rules may be a point, an interval or a disk.
* [Computing a zero-energy launch](zero_target.md) — Using the second term in the large-time expansion to specify the target.
* [AH · Final average velocities and pair energy](escape_observables.md) — How to estimate the eventual drift and which pair stays together at nonnegative energy.
* [AK · When a pair stays bound](bound_pair.md) — A test for permanent separation of the third body, with estimates of its position and the pair’s future encounters.
* [AI · Escape, bounded motion and repeated returns](final_motions.md) — Classifying a complete future at negative energy when the input is a stream of digits.
* [AJ · Sampling one bounded orbit at fixed times](fixed_orbit.md) — A proposed limit on efficient prediction even with a positive distance from collisions.
* [AS · Encoding a sequence in one orbit](arbitrary_records.md) — The proposed construction uses carefully specified real velocities and passes arbitrarily close to total collapse.

## Starting velocities and first lineups

* [A–C · Action, straight paths and the first lineup](collision_minimizers.md) — The comparison principle used in several arguments. The Lean versions have their own precise scope.
* [D · Dropping three bodies from rest](brake_map.md) — Recovering the release triangle from the first lineup with its size retained.
* [E · Two measurements of a direct launch](direct_pair.md) — Uniqueness and analytic dependence, including launches that start by expanding.
* [F · First lineups for unequal masses](shape_rays.md) — A proposed criterion for which straight shapes can be reached first at zero energy.
* [G · Motion between two prescribed shapes and sizes](gram_arcs.md) — Working with the matrix of inner products of the two relative position vectors.
* [H · Positive energy without a lineup](escape_rays.md) — Constructing escaping motions from their limiting velocities.
* [I · Zero energy without a lineup](parabolic_rays.md) — Which shapes can persist without crossing a line?
* [Calculating a direct collapse velocity](collapse_action.md) — How polynomial trial paths can give rigorous bounds on the initial velocity.
* [Excluding an earlier lineup](shape_barrier.md) — A test based on the cost of changing shape.
* [When two limiting velocities coincide](mixed_escape.md) — The direction of the separating pair and an example calculation.
* [Starting at a triple collision](ejection_chart.md) — Local parameters for motion out of the equilateral configuration.

## Earlier lineups and exact decisions

* [J · Counting launches at nonnegative energy](all_collapses.md) — The proposed odd count for regular starting triangles.
* [K · How the number of launches changes](collapse_count.md) — Unequal masses, symmetry and mergers of candidate velocities.
* [L · Bounding earlier lineups](lineup_bound.md) — How the estimate changes as the starting triangle flattens.
* [M · Deciding eventual collapse](negative_decision.md) — The role of exact zero tests when the input is supplied digit by digit.
* [N · Deciding collapse by a deadline](finite_clock.md) — The effect of a lower energy bound and a finite time limit.
* [O · Evaluating at a possible final instant](endpoint_evaluation.md) — Why an exact triple endpoint can be harder to handle than earlier times.
* [P · Returns near collision with unequal masses](unequal_returns.md) — The connections used to construct orbits with many close approaches.
* [Q · Computing a path stopped at collapse](solution_operator.md) — Comparing the information in a full path, its lifetime and a single integral.
* [R · Nearly straight triangles](near_euler.md) — Changes in the launch count near a balanced line.
* [S · Isolating possible launches](launch_atlas.md) — A proposed finite description at nonnegative energy and a method for regular triangles.
* [T · Starting on a line](collinear_launches.md) — Solutions that stay on the line and solutions that leave it.
* [U · Why launch counts can grow near a line](spiral_fibers.md) — How one oscillating direction can allow more and more launches.
* [V · When the launch count stays bounded](real_passages.md) — The complementary side of the straight-line threshold, including equality.

## The seven-pass experiment and its methods

* [Allocating a budget for seven encounters](priced_seven.md) — What a calculation over the whole family provides before subsequent runs.
* [Independent changes to 22 inputs](response_cube.md) — Second-order estimates for times and distances.
* [Multiplying all three velocities by one number](seven_response.md) — A separate family of fourteen formulas for the seven passes.
* [Reconstruction with missing data](encounter_inverse.md) — The calculation behind the conditional Lean proof for twelve of fourteen readings.
* [How a change at launch propagates](variations.md) — Bounds for derivatives of a trajectory with respect to its starting conditions.
* [Three reported collapse launches](velocity_cover.md) — The numerical argument for a specific scalene triangle. Exact rounding checks have separate Lean proofs.
* [A common set of equations for all three pairs](global_flow.md) — The normalization in this draft differs from the one in the [Lean proof of the longest flight](../Spatial.md).
* [Following the changed equations](global_enclosures.md) — Enclosing positions and events between numerical steps.
* [Estimating the cost of the common equations](global_budget.md) — A general upper bound and sources of excessive cost.

## Background for the size calculations

* [When two size records agree](finite_observation_order.md) — A finite upper bound for comparing exact histories.
* [Motion that stays on a line](collinear_inertia_rigidity.md) — What a size history can reveal about the relative gaps.
* [Reconstructing a spatial collision](collision_trace_inverse.md) — An expansion of the size record at an isolated two-body collision.
* [Distinguishing contact from a near miss](collision_event_decidability.md) — What exact detection requires when the input is an infinite sequence of digits.
* [Enclosing positions in three dimensions](spatial_certificate_continuation.md) — How nonzero angular momentum keeps all three bodies from meeting at once.
