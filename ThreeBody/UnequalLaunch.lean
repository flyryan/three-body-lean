module

public import ThreeBody.UnequalData

/-! # Two launches with different initial directions, without numerical orbits -/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody.Unequal
open Scalene (Plane)
open Sundman
variable {T : ℝ} {b : Plane} {V : Bodies Plane}

lemma gravity : C.k = kappa M := Arc.ref_k M _
lemma energy : C.e = -35/8 := by unfold C; rw [Arc.ref_energy]; ring

/-- Even a motion allowed earlier lineups and admissible binary
encounters cannot arrive between these bounds. -/
theorem exclusion {q v : ℝ → Bodies Plane} (H : Total M T q v)
    (hq : q 0 = Q) (he : M.energyOf Q (v 0) = -35/8) :
    T < 1.11 ∨ 6.145 < T := by
  rw [← hq] at he
  have hi : M.spread (q 0) ≤ C.radius θ ^ 2 := by rw [hq]; exact radius
  rcases H.excluded_interval gravity (energy.trans he.symm).le angle hi with h|h
  · exact Or.inl (h.trans_lt times.1)
  exact Or.inr (times.2.1.trans_le h)

theorem expanding (H : Collapse M Q b T V) (he : M.energyOf Q V = -35/8)
    (ht : 6.145 < T) : M.inward Q V < 0 := by
  by_contra! hn
  have h := H.delay_bound hn
  rw [size,area] at h
  unfold Masses.energyOf at he
  have hv : 4 < M.spread V := by linarith only [he,binding]
  have hh : (6:ℝ)^2*4 < T^2*M.spread V :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hv (by norm_num)) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by linarith only [ht] : 6 ≤ T) 2) (by linarith only [hv]))
  norm_num at h
  linarith only [h,hh]

theorem shrinking (H : Collapse M Q b T V) (he : M.energyOf Q V = -35/8)
    (ht : T < C.period/4) : 0 < M.inward Q V := by
  have hv := he.trans energy.symm
  have hi := pow_le_pow_left₀ (sqrt_nonneg _) ((Arc.cutoff_scale M
    (by norm_num : (0:ℝ) < 35/8)).mpr size_test) 2
  rw [sq_sqrt (Placement.size_pos M ⟨Q,geometry.1⟩).le] at hi
  have h₁ := H.excluded_interval gravity hv.ge Arc.cutoff_mem hi
  have h₂ := h₁.resolve_right (by linarith only [ht,C.period_pos,C.cutoff_time])
  exact (mul_pos (neg_pos.mpr (hv.trans_lt C.neg)) H.due).trans_le
    (H.early_speed gravity hv h₂)

theorem count (b : Plane) :
    {V : Bodies Plane | ∃ t, Collapse M Q b t V ∧ M.energyOf Q V = -35/8}.ncard = 2 := by
  have hi : 35/8*√(M.spread Q) ≤ 0.82*kappa M := by
    apply (div_le_iff₀ (kappa_pos M)).mp
    exact le_of_sq_le_sq (by rw [normalized]; norm_num) (by norm_num)
  rw [show (-35:ℝ)/8 = -(35/8) by ring]
  exact two_velocities M geometry.1 b (by norm_num) hi

/-- Fixing the center velocity leaves exactly two time and velocity
pairs. The sign refers to the initial mass-weighted squared size. -/
theorem diagram (b : Plane) :
    ∃ (s u : ℝ) (V W : Bodies Plane), 0 < s ∧ s < 1.11 ∧ 6.145 < u ∧
      0 < M.inward Q V ∧ M.inward Q W < 0 ∧ V ≠ W ∧
      ∀ t U, (Collapse M Q b t U ∧ M.energyOf Q U = -35/8) ↔
        (t = s ∧ U = V) ∨ (t = u ∧ U = W) := by
  obtain ⟨s,u,V,W,hs,ha,hb,hne,hall⟩ :=
    exactly_two_negative M geometry.1 b (by norm_num : (0:ℝ) < 35/8) size_test
  change s < C.period/4 at ha
  change 3*C.period/4 < u at hb
  rw [show -(35/8:ℝ) = -35/8 by ring] at hall
  obtain ⟨hv,he⟩ := (hall s V).mpr (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨hw,hf⟩ := (hall u W).mpr (Or.inr ⟨rfl,rfl⟩)
  have h : s < 1.11 ∨ 6.145 < s := by
    obtain ⟨_,q,v,hq,h₁,h₂⟩ := hv
    exact exclusion (of_fall hq) h₁ (by rw [h₂,he])
  have h' : u < 1.11 ∨ 6.145 < u := by
    obtain ⟨_,q,v,hq,h₁,h₂⟩ := hw
    exact exclusion (of_fall hq) h₁ (by rw [h₂,hf])
  have hi := h.resolve_right (by linarith only [times.2.2.1,ha])
  have hj := h'.resolve_left (by linarith only [times.2.2.2,hb])
  exact ⟨s,u,V,W,hs,hi,hj,shrinking hv he ha,expanding hw hf hj,hne,hall⟩

end ThreeBody.Unequal
