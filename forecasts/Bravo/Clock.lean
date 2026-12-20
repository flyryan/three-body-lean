module

public import Bravo.Signal

@[expose] public section
noncomputable section
namespace Bravo
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Ephem
open Newton.Pythagoras
open Search (realize point)
open Flyout (left right left_pos right_pos)
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
variable {b₀ δ ε θ θ₀ :ℝ} {i j₀:ℕ}
abbrev S (f:ℝ→Triple3) := firstLift system f
abbrev C (f:ℝ→Triple3) := secondLift system f

/-- A single physical sample and the motion controlled by the tidal test. -/
structure Span (f:ℝ→Triple3) : Prop where
  launch : Snapshot (f 67) (deriv f 67)
  trace : outbound.Arc f 67 200

lemma Span.inputs (h:Span f): Signal (S f 67) (C f 67):=
  ⟨h.launch.inputs.1,h.launch.inputs.2⟩

lemma Span.rates (h:Span f) (ht:t∈Icc (67:ℝ) 200) :
    Rates system f 67 t 5.1 25.30 25.58 0.7921 0.0066:=by
  have d:=h.launch.settings
  exact calibrated (h.trace.restrict ht) d.price d.low d.high d.peak d.bound d.forward d.slow d.fast

lemma Span.along (h:Span f) (ht:t∈Icc (67:ℝ) 200):
    HasDerivAt (S f) (angularRate system f t*C f t+perturb driftQ system f t) t :=
  (components (h.trace.restrict ht)).1

lemma Span.small (h:Span f) (ht:t∈Icc (67:ℝ) 200):
    |perturb driftQ system f t|≤0.004:=by
  have a:=h.trace.restrict ht
  have u:=driftQ_bound a ((h.rates ht).root t (right_mem_Icc.mpr ht.1))
  have c:=h.launch.gap.trans (gap_monotone a)
  apply u.trans
  apply le_trans (div_le_div_of_nonneg_left (feeS_pos _ (by norm_num)).le
    (by norm_num) (pow_le_pow_left₀ (by norm_num) c 3))
  rw [feeS,constants.1,gravity]
  norm_num [outbound,system]

lemma Span.angular (h:Span f) (ht:t∈Icc (67:ℝ) 200):0.38 ≤ angularRate system f t:=by
  have a:=h.trace.restrict ht
  have w:5≤ energyRoot system f t:=le_of_sq_le_sq
    ((show (5:ℝ)^2≤25.30 by norm_num).trans (h.rates ht).size.1) (state a).positive.le
  rw [angularRate,Scattering.omega,le_div_iff₀ (state a).pos]
  have z:‖innerPos f t‖≤12.96:=a.inside.2.le
  change 0.38*‖innerPos f t‖≤energyRoot system f t
  linarith only [z,w]

lemma Span.energy (h:Span f) (ht:t∈Icc (67:ℝ) 200):
    25.30*rangeAt f t ≤ 162*(1-C f t) ∧
    162*(1-C f t) ≤ 25.58*rangeAt f t :=by
  have y:= (h.rates ht).size
  have u:162*(1-C f t)=energyRoot system f t^2*rangeAt f t:=by
    rw [C,secondLift,eccC]
    change 162*(1-(1-energyRoot system f t^2 * rangeAt f t/gm system))=_
    rw [gravity]
    ring
  rw [u]
  exact ⟨mul_le_mul_of_nonneg_right y.1 (norm_nonneg _),
    mul_le_mul_of_nonneg_right y.2 (norm_nonneg _)⟩


lemma Span.observed (h:Span f) (hi:i<33)
    (ht:t∈Icc (boundary i) (boundary (i+1))) :
    ∃ d:ℝ,Fit (offset i t) (sign i) (S f t) (C f t) d:=by
  have a:=h.trace.restrict (duration hi ht)
  have y:=h.rates (duration hi ht)
  obtain ⟨θ,w⟩:=lift a
  refine ⟨θ t-goal i,fit h.inputs hi ht ((phase a w y).trans ?_)
    ((trackS a w y.root).trans h.launch.paid.2)
    ((trackC a w y.root).trans h.launch.paid.2)⟩
  have k:=h.launch.tail (feeS_pos outbound (show (0:ℝ)≤5.1 by norm_num)).le
  apply add_le_add le_rfl
  apply le_trans k
  rw [feeS,constants.1,gravity]
  norm_num [outbound,system]

end Bravo
