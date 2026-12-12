module

public import ThreeBody.Crossing
public import ThreeBody.Area
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Labeled shapes, two reflections and the equilateral pole -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q : Path E} {T S : ℝ}

/-- The normalized Gram entries are coordinates on the closed shape disk. -/
def Euler.Path.shape (P : Path E) (t : ℝ) : ℝ × ℝ :=
  (‖P.x t‖^2/P.I t, ⟪P.x t,P.y t⟫/P.I t)

lemma match_columns {x y u v : E} (hx : ‖x‖ = ‖u‖) (hy : ‖y‖ = ‖v‖)
    (hi : ⟪x,y⟫ = ⟪u,v⟫) : ∃ R : E ≃ₗᵢ[ℝ] E, R x = u ∧ R y = v := by
  let A := (ℝ ∙ (x-u))ᗮ.reflection
  have hA : A x = u := reflection_sub hx
  let B := (ℝ ∙ (A y-v))ᗮ.reflection
  have hB : B (A y) = v := reflection_sub ((A.norm_map y).trans hy)
  have hC : B u = u := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left,inner_sub_right]
    have he := A.inner_map_map x y
    rw [hA,hi] at he
    exact sub_eq_zero.mpr he
  exact ⟨A.trans B,show B (A x) = u from hA ▸ hC,hB⟩

lemma meeting_of_shape (hp : 0 < P.I T) (hq : 0 < Q.I S)
    (he : P.shape T = Q.shape S) :
    ∃ (R : E ≃ₗᵢ[ℝ] E) (s : ℝ), Meeting P Q T S R s := by
  let s := Real.sqrt (Q.I S/P.I T)
  have hs := Real.sqrt_pos.mpr (div_pos hq hp)
  have hs2 : s^2 = Q.I S/P.I T := Real.sq_sqrt (div_pos hq hp).le
  have h1 : ‖P.x T‖^2/P.I T = ‖Q.x S‖^2/Q.I S := congrArg Prod.fst he
  have h2 : ⟪P.x T,P.y T⟫/P.I T = ⟪Q.x S,Q.y S⟫/Q.I S := congrArg Prod.snd he
  have h3 : ‖P.y T‖^2/P.I T = ‖Q.y S‖^2/Q.I S := by
    rw [show ‖P.y T‖^2 = P.I T - ‖P.x T‖^2 by unfold Path.I; ring,
      show ‖Q.y S‖^2 = Q.I S - ‖Q.x S‖^2 by unfold Path.I; ring,sub_div,sub_div,
      div_self hp.ne',div_self hq.ne',h1]
  have hh {a b : ℝ} (h : a/P.I T = b/Q.I S) : s^2*a = b := by
    rw [hs2]; field_simp at h ⊢; linarith only [h]
  have hn {a b : E} (h : ‖a‖^2/P.I T = ‖b‖^2/Q.I S) : ‖s • a‖ = ‖b‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hh h]
  have hi : ⟪s • P.x T,s • P.y T⟫ = ⟪Q.x S,Q.y S⟫ := by
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,hh h2]
  obtain ⟨R,hx,hy⟩ := match_columns (hn h1) (hn h3) hi
  rw [map_smul] at hx hy
  exact ⟨R,s,hs,hx.symm,hy.symm⟩

lemma pole_shape (hp : 0 < P.I T) (hz : P.zeta T = 1) :
    P.shape T = (1/2,0) := by
  rw [Path.zeta,div_eq_iff (sq_pos_of_pos hp).ne'] at hz
  unfold Path.I Path.detGram at hz
  have h : (‖P.x T‖^2 - ‖P.y T‖^2)^2 + (2*⟪P.x T,P.y T⟫)^2 = 0 := by
    linarith only [hz]
  obtain ⟨hx,hy⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
  rw [sq_eq_zero_iff] at hx hy
  apply Prod.ext
  · change ‖P.x T‖^2/P.I T = 1/2
    rw [div_eq_iff hp.ne',Path.I]
    linarith only [hx]
  · change ⟪P.x T,P.y T⟫/P.I T = 0
    rw [div_eq_iff hp.ne']
    linarith only [hy]

namespace FirstHit
variable {ι : Type*} [Fintype ι] [Nonempty ι] {D : Euler ι}

theorem simple (H : FirstHit D T P) : InjOn P.shape (Ioo 0 T) := by
  intro u hu v hv he
  obtain ⟨R,s,m⟩ := meeting_of_shape (H.I_pos hu) (H.I_pos hv) he
  have hh := (H.noncrossing H hu hv m).2.1
  have h0 := hu.1
  have hp := H.time
  field_simp at hh
  linarith only [hh]

lemma off_pole (H : FirstHit equal T P) {t : ℝ} (ht : t ∈ Ioo 0 T) : P.zeta t < 1 := by
  by_contra! hn
  obtain ⟨s,hs,hst⟩ := exists_between ht.1
  have hs' : s ∈ Ioo 0 T := ⟨hs,hst.trans ht.2⟩
  have h1 := (H.shape_bounds H.free hs').2.1
  have h2 := H.area_nonincreasing H.free hs' ht hst.le
  have h3 := (H.shape_bounds H.free ht).2.1
  exact hst.ne (H.simple hs' ht ((pole_shape (H.I_pos hs') (by linarith)).trans
    (pole_shape (H.I_pos ht) (by linarith)).symm))

end FirstHit

end ThreeBody
