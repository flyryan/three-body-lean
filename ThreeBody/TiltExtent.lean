module

public import ThreeBody.TiltLaw

/-! # Uniform variation of the three distances over the whole fall -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

/-- Uniformity follows by choosing a violating time independently for each release. -/
lemma every_site {J : ι → Set ℝ} (hne : ∀ i, (J i).Nonempty) {P : ι → ℝ → Prop}
    (h : ∀ τ : ι → ℝ, (∀ i, τ i ∈ J i) → ∀ᶠ i in L, P i (τ i)) :
    ∀ᶠ i in L, ∀ t ∈ J i, P i t := by
  classical
  let bad i := ∃ t ∈ J i, ¬ P i t
  let τ i := if hi : bad i then hi.choose else (hne i).choose
  have hτ (i) : τ i ∈ J i := by
    unfold τ
    split
    · next hi => exact hi.choose_spec.1
    exact (hne i).choose_spec
  filter_upwards [h τ hτ] with i hi t ht
  by_contra hn
  have hb : bad i := ⟨t,ht,hn⟩
  rw [show τ i = hb.choose from dite_eq_left hb] at hi
  exact hb.choose_spec.2 hi

lemma approach {f g : ι → ℝ} (hg : Tendsto g L (𝓝 0))
    (h : ∀ᶠ i in L, |f i-c| ≤ g i) : Tendsto f L (𝓝 c) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_const_nhds.squeeze' hg (Eventually.of_forall fun _ => dist_nonneg)
    (by simpa only [Real.dist_eq] using h)

namespace ReleaseData
variable (D : ReleaseData E M)

lemma energy_pos : 0 < D.h₀ := Sundman.binding_pos M (Sundman.ordinary_triangle M D.start)

def span := 1 + 2 * Edge.reach M D.h₀

lemma span_ge : 1 ≤ D.span := le_add_of_nonneg_right (mul_nonneg (by norm_num) (sqrt_nonneg _))

lemma to_finish (ht : t ∈ Icc 0 D.T) :
    dist (distances (D.q t)) (distances (D.q D.T)) ≤ Edge.reach M D.h₀ :=
  le_sqrt_of_sq_le ((D.first.toContact.final_lengths D.energy_pos rfl ht).trans
    (mul_le_mul_of_nonneg_right ((sub_le_self D.T ht.1).trans D.first.toContact.time_lt.le)
      (lengthCost_pos M D.energy_pos).le))

lemma change (ht : t ∈ Icc 0 D.T) :
    |left (D.q t)-left (D.q 0)| ≤ D.span-1 ∧
    |‖x (D.q t)‖-‖x (D.q 0)‖| ≤ D.span-1 ∧
    |right (D.q t)-right (D.q 0)| ≤ D.span-1 := by
  rw [span,add_sub_cancel_left,two_mul]
  exact distance_bounds ((dist_triangle_right _ _ _).trans
    (add_le_add (D.to_finish ht) (D.to_finish (left_mem_Icc.mpr D.first.time.le))))

lemma inner_bound (ht : t ∈ Icc 0 D.T) : ‖x (D.q t)‖ ≤ D.span := by
  have hh := (D.change ht).2.1
  rw [D.unit] at hh
  linarith only [(abs_le.mp hh).2]

lemma outer_bounds (ht : t ∈ Icc 0 D.T) :
    |left (D.q t)-radius M (D.q 0)| ≤ D.span ∧
    |right (D.q t)-radius M (D.q 0)| ≤ D.span := by
  have hl := left_diff M (D.q 0)
  have hr := right_diff M (D.q 0)
  rw [D.unit,abs_sub_comm] at hl hr
  obtain ⟨ha,_,hb⟩ := D.change ht
  exact ⟨(abs_sub_le _ _ _).trans ((add_le_add ha hl).trans (sub_add_cancel _ _).le),
    (abs_sub_le _ _ _).trans ((add_le_add hb hr).trans (sub_add_cancel _ _).le)⟩

end ReleaseData

def Remote (L : Filter ι) (D : ι → ReleaseData E M) :=
  Tendsto (fun i => (D i).ε) L (𝓝 0)

end Far

end ThreeBody.Release
