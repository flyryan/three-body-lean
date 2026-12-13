module

public import ThreeBody.SpaceNewtonTransportLinear

/-! # Simultaneous force error from perturbed positions, masses and gravity. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

open Local Search
variable {L : Law} {M₀ : Masses} {B₀ B₁ : Box} {g : Panel} {μ : E} {H : Square}
  {r δ ε γ eQ eV T : ℚ}
variable {b : Bundle} {ξ : Axis → ℝ} {η : ℚ}

lemma change_diff (P A B : Triple3) :
    change P (A-B) = change P A - change P B := by
  rw [eq_sub_iff_add_eq,←change_add,sub_add_cancel]

lemma change_lip (hd : 0 < d) (hp : Apart P d) (A B : Triple3) :
    ‖gravity M (change P A) - gravity M (change P B)‖ ≤ rate M d * ‖A-B‖ := by
  have h {u v : E} (hu : d ≤ ‖u‖) (hv : ‖v‖ ≤ 2*‖A-B‖) :
      ‖variation u v‖ ≤ 2*(2*‖A-B‖)/d^3 :=
    (variation_bound hd hu v).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) (by positivity))
  have he : gaps (A-B) = gaps A - gaps B := by
    simp only [gaps,Prod.fst_sub,Prod.snd_sub,Prod.mk_sub_mk]
    congr 1
    · abel
    congr 1 <;> abel
  have hg := gaps_close (le_refl ‖A-B‖)
  rw [←he] at hg
  obtain ⟨a,b,c⟩ := split_bound hg
  rw [gravity_sub,←change_diff]
  have hc : ‖change P (A-B)‖ ≤ 2*(2*‖A-B‖)/d^3 :=
    join_bound (h hp.1 a) (h hp.2.1 b) (h hp.2.2 c)
  exact (gravity_norm M hc).trans_eq (by rw [rate]; ring)

lemma pulls_error (hd : 0 < d) (hp : Apart P (d+2*ρ)) (hh : ‖Q-P‖ ≤ ρ) :
    ‖pulls Q - pulls P - change P (Q-P)‖ ≤ 12*ρ^2/d^4 := by
  have he : gaps (Q-P) = gaps Q - gaps P := by
    simp only [gaps,Prod.fst_sub,Prod.snd_sub,Prod.mk_sub_mk]
    congr 1
    · abel
    congr 1 <;> abel
  obtain ⟨a,b,c⟩ := split_bound (gaps_close hh)
  rw [change,he]
  exact join_bound (pull_remainder hd hp.1 a) (pull_remainder hd hp.2.1 b)
    (pull_remainder hd hp.2.2 c)

lemma force_error (hl : L.Matches M₀) (hn : Tight.Nearby L δ M) (hd : 0 < d)
    (hp : Apart P (d+2*ρ)) (hh : ‖Q-P‖ ≤ ρ) (V : Triple3) :
    ‖M.accel Q - M₀.accel P - tangent M₀ P (V,parameter M L)‖ ≤
      12*(L.total:ℝ)*ρ^2/d^4 + 8*(δ:ℝ)*ρ/d^3 + rate M₀ d * ‖Q-P-V‖ := by
  have hpo := hp.weaken (show d ≤ d+2*ρ by
    have := (norm_nonneg _).trans hh
    linarith)
  have hw : M.accel Q - M₀.accel P - tangent M₀ P (V,parameter M L) =
      gravity M₀ (pulls Q - pulls P - change P (Q-P)) +
      (load (parameter M L) (pulls Q) - load (parameter M L) (pulls P)) +
      (gravity M₀ (change P (Q-P)) - gravity M₀ (change P V)) := by
    rw [←gravity_sub,←gravity_sub,←load_accel hl]
    change M.accel Q - M₀.accel P -
      (gravity M₀ (change P V) + load (parameter M L) (pulls P)) =
      M₀.accel Q - M₀.accel P - gravity M₀ (change P (Q-P)) +
      (M.accel Q - M₀.accel Q - load (parameter M L) (pulls P)) + _
    abel
  rw [hw]
  apply (norm_add_le _ _).trans
  apply add_le_add _ (change_lip hd hpo _ _)
  apply (norm_add_le _ _).trans
  apply add_le_add _ (load_error hn hd hpo (hp.move hh) hh)
  exact (gravity_norm M₀ (pulls_error hd hp hh)).trans_eq (by rw [hl.sum]; ring)

end Transport

end Newton

end ThreeBody.Space
