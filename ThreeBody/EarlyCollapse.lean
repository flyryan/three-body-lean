module

public import ThreeBody.ShortAngle

/-! # Uniqueness of the early direct launch at negative energy -/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody
open Sundman

namespace Sundman.Arc
variable {u θ : ℝ} (C : Arc)

lemma angle_bound (hu : u ∈ Ioc 0 cutoff) : u ≤ 3*sin u := by
  rcases hu.2.eq_or_lt with h|h
  · rw [h,cutoff_eq]
  exact (smaller_angle (Ioo_subset_Ioc_self cutoff_mem) cutoff_eq.ge hu.1 h).le

lemma cutoff_inside : cutoff ∈ Ioo 0 (2*π) :=
  ⟨cutoff_mem.1,by linarith only [cutoff_mem.2,pi_pos]⟩

lemma short_radial (hu : u ∈ Ioc 0 cutoff) :
    -C.e*C.elapsed u ≤ C.radius u*C.velocity u := by
  have hu' : u ∈ Ioo 0 (2*π) := ⟨hu.1,hu.2.trans_lt cutoff_inside.2⟩
  rw [C.momentum hu']
  have he : -C.e*C.elapsed u = (C.a*C.l)*(u-sin u)/2 := by
    have := C.speed
    unfold e elapsed
    field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (angle_bound hu) (mul_pos C.axis C.speed).le]

theorem cutoff_scale (M : Masses) {H R : ℝ} (h : 0 < H) :
    R ≤ (reference M h).radius cutoff ↔ H*R ≤ ratio*kappa M := by
  change R ≤ kappa M/(2*H)*(1-cos cutoff) ↔ _
  unfold ratio
  field_simp

end Sundman.Arc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {C : Arc} {T S : ℝ} {Q V W : Bodies E} {b : E}

/-- This necessary inward speed applies to all total collisions in the
stated time and energy range, even with earlier ordinary alignments. -/
theorem Sundman.Total.early_speed {q v : ℝ → Bodies E} (H : Total M T q v)
    (hc : C.k = kappa M) (he : M.energyOf (q 0) (v 0) = C.e)
    (ht : T ≤ C.elapsed Arc.cutoff) :
    -(M.energyOf (q 0) (v 0))*T ≤ M.inward (q 0) (v 0) := by
  obtain ⟨u,hu,h⟩ := intermediate_value_Icc Arc.cutoff_mem.1.le
    C.elapsed_cont.continuousOn (show T ∈ Icc (C.elapsed 0) (C.elapsed Arc.cutoff)
      from ⟨by simpa using H.time.le,ht⟩)
  have hu' : 0 < u := hu.1.lt_of_ne fun h' =>
    H.time.ne (by rw [← h,← h',Arc.elapsed_zero])
  have hθ : u ∈ Ioo 0 (2*π) := ⟨hu',hu.2.trans_lt Arc.cutoff_inside.2⟩
  obtain ⟨hi,hd⟩ := H.at_angle hc he.ge hθ h
  have hv : 0 < C.velocity u :=
    div_pos (mul_pos C.speed (sin_pos_of_pos_of_lt_pi hu' (hu.2.trans_lt Arc.cutoff_mem.2)))
      (Arc.gap_pos hθ)
  rw [he,← h]
  refine (C.short_radial ⟨hu',hu.2⟩).trans ?_
  apply le_of_mul_le_mul_left _ (C.radius_pos hθ)
  linarith only [hd,mul_le_mul_of_nonneg_right hi hv.le]

theorem Collapse.early_speed (H : Collapse M Q b T V) (hc : C.k = kappa M)
    (he : M.energyOf Q V = C.e) (ht : T ≤ C.elapsed Arc.cutoff) :
    -(M.energyOf Q V)*T ≤ M.inward Q V := by
  obtain ⟨_,q,v,h,rfl,rfl⟩ := H
  exact (of_fall h).early_speed hc he ht

theorem Collapse.only_early (H : Collapse M Q b T V) (G : Collapse M Q b S W)
    (hc : C.k = kappa M) (he : M.energyOf Q V = C.e) (he' : M.energyOf Q W = C.e)
    (ht : T ≤ C.elapsed Arc.cutoff) (hs : S ≤ C.elapsed Arc.cutoff) :
    S = T := by
  rcases lt_trichotomy S T with h|h|h
  · have hh := H.early_order G h (he.le.trans C.neg.le) (H.early_speed hc he ht)
    exact False.elim (hh.ne (he.trans he'.symm))
  · exact h
  have hh := G.early_order H h (he'.le.trans C.neg.le) (G.early_speed hc he' hs)
  exact False.elim (hh.ne (he'.trans he.symm))

end ThreeBody
