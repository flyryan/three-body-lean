module

public import ThreeBody.SpatialShearChord
public import ThreeBody.SpatialNamesReserve

/-! # Cauchy data with the exact same integrals at every precision -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)


lemma placed_le (p : ℝ) (x y : E) :
    ‖placed p x - placed p y‖ ≤ ‖x-y‖ := by
  rw [placed_formula,placed_formula]
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,add_sub_add_left_eq_sub,
    ←smul_sub,norm_smul,Real.norm_eq_abs,max_le_iff]
  exact ⟨mul_le_of_le_one_left (norm_nonneg _) (by norm_num),
    mul_le_of_le_one_left (norm_nonneg _) (by norm_num),
    mul_le_of_le_one_left (norm_nonneg _) (by norm_num)⟩

lemma initial_le (hp : 1 ≤ p) (hq : p ≤ 2) (s t : ℝ) :
    ‖initial p s - initial p t‖ ≤ |s-t| :=
  (placed_le p _ _).trans (chord_le hp hq s t)

theorem match_level (p s : ℝ) : Level p (initial p s) :=
  ⟨preserved p s,dilation p s⟩

theorem near_coast (hp : 1 ≤ p) (hq : p ≤ 2) (ha : 0 < a) :
    ∃ V, Level p V ∧ ‖V - coast p‖ < a ∧
      (∃ D f, MaximalFlight mass lineUp V D f) ∧
      ∀ D f, MaximalFlight mass lineUp V D f →
        Ici 0 ⊆ D ∧ Outcome D f ∧ ∀ t ≥ 0, Sundman.ordinary (f t) := by
  let s := min (a/2) (1/2)
  have hs : 0 < s := by unfold s; positivity
  have ht := initial_le hp hq s 0
  rw [initial_zero,sub_zero,abs_of_pos hs] at ht
  have hh : Window p s := ⟨hp,by
    rw [abs_of_pos (mul_pos (by linarith) hs)]
    nlinarith only [hq,hs,show s ≤ 1/2 from min_le_right _ _]⟩
  have hn : 0 < transverse p s := by
    have : 0 < p := by linarith
    unfold transverse
    positivity
  refine ⟨_,match_level p s,ht.trans_lt ((min_le_left _ _).trans_lt (half_lt_self ha)),
    spatial _ _ _ ordinary,fun _ _ H => ?_⟩
  have hf := fate H hh.profile
  exact ⟨hf.complete,hf.escape,fun t h => (hf.free hn.ne' t h).1⟩

end Example

end Tidal.Shear

end ThreeBody.Space
