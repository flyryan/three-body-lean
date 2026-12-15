module

public import ThreeBody.SpaceFlyoutCoulombNormal

/-! # A fixed line for the inner displacement forces repeated head-on returns -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Average (minima_top at_minima denominator late_minima length_limit)
variable {l : Filter ℝ}

lemma collinear (hd : ‖d‖ = 1) (hm : moment d x = 0) :
    x = ⟪x,d⟫ • d := by
  have hh := moment_norm d x
  rw [hm,norm_zero,hd,real_inner_comm x d] at hh
  have hz : ‖x-⟪x,d⟫ • d‖^2 = 0 := by
    rw [norm_sub_sq_real,norm_smul,hd,mul_one,Real.norm_eq_abs,sq_abs,real_inner_smul_right]
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

def FixedLine (f : ℝ → Triple3) : Prop :=
  ∃ d : E, ‖d‖ = 1 ∧ ∀ᶠ t in atTop, moment d (pair (f t)) = 0

lemma FixedLine.head_on (h : FixedLine f) (H : Flight M e D f) (ho : Outcome D f) :
    ∀ᶠ t in atTop, BoundedPair.turn f t = 0 := by
  obtain ⟨d,hd,hm⟩ := h
  obtain ⟨T,hT⟩ := eventually_atTop.mp hm
  filter_upwards [eventually_gt_atTop T,Average.apart ho] with t ht hh
  by_cases hz : pair (f t) = 0
  · exact BoundedPair.turn_zero (norm_eq_zero.mpr hz)
  have ho := Ejection.outside_regular hh.2 (norm_pos_iff.mpr hz)
  have hx := pair_deriv (((H.laws t hh.1).regular ho).2.1.hasDerivAt)
  have hv := (across d).hasFDerivAt.comp_hasDerivAt t hx
  have he : (across d) ∘ (fun u => pair (f u)) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [lt_mem_nhds ht] with u hu
    exact hT u hu.le
  have h₀ : moment d (pair (deriv f t)) = 0 :=
    hv.unique ((hasDerivAt_const t (0:E)).congr_of_eventuallyEq he)
  change moment (pair (f t)) (pair (deriv f t)) = 0
  rw [collinear hd (hT t ht.le),moment_scale,h₀,smul_zero]

theorem contacts_of_head_on (H : Ejection.Journey M e D f) (h : Outcome D f)
    (hs : ∀ᶠ t in atTop, BoundedPair.turn f t = 0) : Contacts f := by
  have hz : Tendsto (BoundedPair.turn f) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hs.mono fun _ he => he.symm)
  obtain ⟨g,_⟩ := RadialPhase.make_clock H h hz
  have := late_minima g
  apply frequently_atTop.mpr
  intro b
  obtain ⟨t,ht,hm,hi,he⟩ := (((eventually_ge_atTop b).filter_mono (minima_top (f:=f))).and
    (at_minima.and ((g.impact_iff.filter_mono minima_top).and
      (hs.filter_mono minima_top)))).exists
  exact ⟨t,ht,norm_eq_zero.mpr ((hi hm).mpr he)⟩

end Tidal.LongRange

end ThreeBody.Space
