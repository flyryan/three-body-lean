module

public import ThreeBody.Fan

/-! # A quantitative rank estimate that survives uniform convergence -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
variable {D : Euler ι} {P : Path E} {δ k T : ℝ}


def gap (R : E ≃ₗᵢ[ℝ] E) (p q : E) := ‖R p-p‖^2 + ‖R q-q‖^2

def Spread (x y : ℝ → E) :=
  ∀ R : E ≃ₗᵢ[ℝ] E, AntitoneOn (fun t => gap R (x t) (y t) / t^2) inside ∧
    MonotoneOn (fun t => gap R (x t) (y t) / (1-t)^2) inside

lemma gap_cont (R : E ≃ₗᵢ[ℝ] E) {α : Type*} [TopologicalSpace α] {x y : α → E}
    {s : Set α} (hx : ContinuousOn x s) (hy : ContinuousOn y s) :
    ContinuousOn (fun t => gap R (x t) (y t)) s :=
  (((R.continuous.comp_continuousOn hx).sub hx).norm.pow 2).add
    (((R.continuous.comp_continuousOn hy).sub hy).norm.pow 2)

lemma gap_limit (R : E ≃ₗᵢ[ℝ] E) {α : Type*} {f : Filter α} {x y : α → E} {p q : E}
    (hx : Tendsto x f (𝓝 p)) (hy : Tendsto y f (𝓝 q)) :
    Tendsto (fun t => gap R (x t) (y t)) f (𝓝 (gap R p q)) :=
  ((((R.continuous.tendsto _).comp hx).sub hx).norm.pow 2).add
    ((((R.continuous.tendsto _).comp hy).sub hy).norm.pow 2)

lemma Spread.limit {α : Type*} {f : Filter α} [f.NeBot] {x y : α → ℝ → E} {p q : ℝ → E}
    (H : ∀ n, Spread (x n) (y n)) (hx : ∀ t ∈ inside, Tendsto (fun n => x n t) f (𝓝 (p t)))
    (hy : ∀ t ∈ inside, Tendsto (fun n => y n t) f (𝓝 (q t))) : Spread p q := by
  intro R
  constructor <;> intro a ha b hb hab
  · exact le_of_tendsto_of_tendsto' ((gap_limit R (hx b hb) (hy b hb)).div_const _)
      ((gap_limit R (hx a ha) (hy a ha)).div_const _) (fun n => (H n R).1 ha hb hab)
  · exact le_of_tendsto_of_tendsto' ((gap_limit R (hx a ha) (hy a ha)).div_const _)
      ((gap_limit R (hx b hb) (hy b hb)).div_const _) (fun n => (H n R).2 ha hb hab)

lemma Spread.rigid {x y : ℝ → E} (H : Spread x y)
    {t : ℝ} (ht : t ∈ inside) {R : E ≃ₗᵢ[ℝ] E}
    (hx : R (x t) = x t) (hy : R (y t) = y t) (s : ℝ) (hs : s ∈ inside) :
    R (x s) = x s ∧ R (y s) = y s := by
  have he : gap R (x t) (y t) = 0 := by simp [gap,hx,hy]
  have hh : gap R (x s) (y s) ≤ 0 := by
    rcases le_total t s with h|h
    · have hh := (H R).1 ht hs h
      dsimp only at hh
      rw [he,zero_div,div_le_iff₀ (sq_pos_of_pos hs.1),zero_mul] at hh
      exact hh
    · have hh := (H R).2 hs ht h
      dsimp only at hh
      rw [he,zero_div,div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hs.2)),zero_mul] at hh
      exact hh
  unfold gap at hh
  have hp : ∀ a b : E, ‖a-b‖^2 ≤ 0 → a = b := by
    intro a b h
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))))
  exact ⟨hp _ _ ((le_add_of_nonneg_right (sq_nonneg _)).trans hh),
    hp _ _ ((le_add_of_nonneg_left (sq_nonneg _)).trans hh)⟩

lemma Spread.rank {x y : ℝ → E} (H : Spread x y) {s : ℝ} (hs : s ∈ inside)
    (hp : independent (x s) (y s)) (t : ℝ) (ht : t ∈ inside) : independent (x t) (y t) :=
  rank_transfer hp (fun _ hx hy => H.rigid ht hx hy s hs)

lemma Spread.end_rank {x y : ℝ → E} (H : Spread x y)
    (hx : ContinuousOn x unit) (hy : ContinuousOn y unit)
    (hp : independent (x 1) (y 1)) (t : ℝ) (ht : t ∈ inside) : independent (x t) (y t) := by
  apply rank_transfer hp
  intro R h1 h2
  have h := H.rigid ht h1 h2
  exact ⟨end_eq zero_lt_one (R.continuous.comp_continuousOn hx) hx (fun s hs => (h s hs).1),
    end_eq zero_lt_one (R.continuous.comp_continuousOn hy) hy (fun s hs => (h s hs).2)⟩

end Variational

open Variational

namespace Fan
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
variable {D : Euler ι} {P : Path E} {δ k T : ℝ}
variable (H : Fan D δ k 1 P)
include H

lemma gap_deriv (R : E ≃ₗᵢ[ℝ] E) {t : ℝ} (ht : t ∈ inside) :
    HasDerivAt (fun s => gap R (P.x s) (P.y s))
      (2*(P.tensor t).Q (R (P.x t)-P.x t) (R (P.y t)-P.y t)) t := by
  have hx := (H.flow t ht).dx
  have hy := (H.flow t ht).dy
  convert! ((iso_deriv R hx).sub hx).norm_sq.add ((iso_deriv R hy).sub hy).norm_sq using 1
  obtain ⟨hv,hw⟩ := H.rep ht
  rw [Form.eval_inner,hv,hw]
  simp only [Pi.sub_apply,Form.X,Form.Y,map_add,map_smul,smul_sub,
    inner_add_right,inner_sub_right]
  ring

lemma spread : Spread P.x P.y := by
  intro R
  have dh (t : ℝ) (ht : t ∈ inside) := H.gap_deriv R ht
  constructor
  · apply anti_open fun t ht => (dh t ht).div ((hasDerivAt_id' t).pow 2)
      (sq_pos_of_pos ht.1).ne'
    intro t ht
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hu := (le_div_iff₀ ht.1).mp (H.upper ht (R (P.x t)-P.x t) (R (P.y t)-P.y t))
    norm_num [gap,Pi.pow_apply]
    linarith only [mul_le_mul_of_nonneg_right hu ht.1.le]
  · apply mono_open fun t ht => (dh t ht).div (((hasDerivAt_id' t).const_sub 1).pow 2)
      (sq_pos_of_pos (sub_pos.mpr ht.2)).ne'
    intro t ht
    apply div_nonneg _ (sq_nonneg _)
    have hl := (div_le_iff₀ (sub_pos.mpr ht.2)).mp
      (H.lower ht (R (P.x t)-P.x t) (R (P.y t)-P.y t))
    norm_num [gap,Pi.pow_apply]
    linarith only [mul_le_mul_of_nonneg_right hl (sub_pos.mpr ht.2).le]

end Fan

end ThreeBody
