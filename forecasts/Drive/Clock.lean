module

public import Drive.Root

@[expose] public section
noncomputable section
namespace Drive
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Seven (masses)
open Ephem
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3} {D : Set ℝ}
  {a b c d e k s t T u v l h r p q x y σ ε θ θ₀ : ℝ} {i j : ℕ}

abbrev S (f:ℝ→Triple3) := firstLift masses f
abbrev C (f:ℝ→Triple3) := secondLift masses f

/-- A single physical sample and the motion controlled by the tidal test. -/
structure Span (f:ℝ→Triple3) : Prop where
  launch : Sample (f 72) (deriv f 72)
  trace : outgoing.Arc f 72 1001

lemma Span.inputs (h:Span f): Inputs (S f 72) (C f 72):=
  ⟨h.launch.inputs.1,h.launch.inputs.2⟩

lemma Span.rates (h:Span f) (ht:t∈Icc (72:ℝ) 1001) :
    Rates masses f 72 t 4.1 16.289425 16.289941 7.305105 0.000174:=by
  have d:=h.launch.settings
  exact calibrated (h.trace.restrict ht) d.price d.low d.high d.peak d.bound d.forward d.slow d.fast

lemma Span.compared (h:Span f) (g:Tag (S f 72) (C f 72) u ε)
    (ht:t∈Icc (72:ℝ) 1001) :
    ∃ d, At (delay u t) ε (S f t) (C f t) d:=by
  have a:=h.trace.restrict ht
  have y:=h.rates ht
  obtain ⟨θ,w⟩:=lift a
  refine ⟨θ t-u, meet h.inputs g ((mean_bound a w y).trans ?_)
    ((trackS a w y.root).trans h.launch.paid.2)
    ((trackC a w y.root).trans h.launch.paid.2)⟩
  linarith only [ht.2,h.launch.paid.1]

lemma Span.along (h:Span f) (ht:t∈Icc (72:ℝ) 1001):
    HasDerivAt (S f) (angularRate masses f t*C f t+perturb driftQ masses f t) t :=
  (components (h.trace.restrict ht)).1

lemma Span.small (h:Span f) (ht:t∈Icc (72:ℝ) 1001):
    |perturb driftQ masses f t|≤0.001:=by
  have a:=h.trace.restrict ht
  have u:=driftQ_bound a ((h.rates ht).root t (right_mem_Icc.mpr ht.1))
  have c:=h.launch.gap.trans (gap_monotone a)
  apply u.trans
  apply le_trans (div_le_div_of_nonneg_left (feeS_pos _ (by norm_num)).le
    (by norm_num) (pow_le_pow_left₀ (by norm_num) c 3))
  rw [feeS,constants.1,gm_first]
  norm_num [outgoing,masses]

lemma Span.angular (h:Span f) (ht:t∈Icc (72:ℝ) 1001):3 ≤ angularRate masses f t:=by
  have a:=h.trace.restrict ht
  have w:4≤ energyRoot masses f t:=le_of_sq_le_sq
    ((show (4:ℝ)^2≤16.289425 by norm_num).trans (h.rates ht).size.1) (state a).positive.le
  rw [angularRate,Scattering.omega,le_div_iff₀ (state a).pos]
  have z:‖innerPos f t‖≤9/8:=a.inside.2.le
  change 3*‖innerPos f t‖≤energyRoot masses f t
  linarith only [z,w]

lemma Span.energy (h:Span f) (ht:t∈Icc (72:ℝ) 1001):
    16.289425*rangeAt f t ≤ 9*(1-C f t) ∧
    9*(1-C f t) ≤ 16.289941*rangeAt f t :=by
  have y:= (h.rates ht).size
  have u:9*(1-C f t)=energyRoot masses f t^2*rangeAt f t:=by
    rw [C,secondLift,eccC]
    change 9*(1-(1-energyRoot masses f t^2 * rangeAt f t/gm masses))=_
    rw [gm_first]
    ring
  rw [u]
  exact ⟨mul_le_mul_of_nonneg_right y.1 (norm_nonneg _),
    mul_le_mul_of_nonneg_right y.2 (norm_nonneg _)⟩

end Drive
