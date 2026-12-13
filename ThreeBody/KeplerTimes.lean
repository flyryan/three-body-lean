module

public import ThreeBody.KeplerEndpoint
public import ThreeBody.ShortBranch

/-! # Forbidden arrival times, including for indirect approaches

If the physical energy is at least that of the radial reference and the
starting radius is too small to reach the top of that arc, a whole
interval of possible arrival times is ruled out.
-/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody
namespace Sundman
namespace Arc

def reference (M : Masses) {H : ℝ} (h : 0 < H) : Arc where
  a := kappa M / (2*H)
  l := √(2*H)
  axis := div_pos (kappa_pos M) (by positivity)
  speed := by positivity

lemma ref_energy (M : Masses) {H : ℝ} (h : 0 < H) : (reference M h).e = -H := by
  simp only [e,reference,sq_sqrt (by positivity : 0 ≤ 2*H)]
  ring

lemma ref_k (M : Masses) {H : ℝ} (h : 0 < H) : (reference M h).k = kappa M := by
  simp only [k,reference,sq_sqrt (by positivity : 0 ≤ 2*H)]
  field_simp

lemma ref_peak (M : Masses) {H : ℝ} (h : 0 < H) : (reference M h).radius π = kappa M/H := by
  rw [radius_pi]
  change 2*(kappa M/(2*H)) = _
  ring

variable (C : Arc) {u θ T : ℝ}

def period := C.elapsed (2*π)

lemma period_pos : 0 < C.period := C.elapsed_pos (by positivity)
lemma half_period : C.period = 2*C.elapsed π := by
  simp [period,elapsed]
  ring

lemma other_time (θ : ℝ) : C.elapsed (2*π-θ) = C.period-C.elapsed θ := by
  simp [period,elapsed]
  ring

lemma other_radius (θ : ℝ) : C.radius (2*π-θ) = C.radius θ := by simp [radius]

theorem angle_of_time (ht : 0 < T) (hp : T < C.period) :
    ∃ u ∈ Ioo 0 (2*π), C.elapsed u = T :=
  intermediate_value_Ioo (by positivity) C.elapsed_cont.continuousOn
    (show T ∈ Ioo _ _ from ⟨C.elapsed_zero.symm ▸ ht,hp⟩)

theorem middle_larger (hθ : θ ∈ Ioo 0 π) (hu : u ∈ Ioo θ (2*π-θ)) :
    C.radius θ < C.radius u := by
  have h := Ioo_subset_Icc_self hθ
  rcases le_or_gt u π with h'|h'
  · exact C.radius_mono h ⟨hθ.1.le.trans hu.1.le,h'⟩ hu.1
  rw [← C.other_radius u]
  exact C.radius_mono h ⟨by linarith only [hu.2,hθ.1],by linarith only [h']⟩
    (by linarith only [hu.2])

end Arc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {C : Arc} {T u θ : ℝ} {q v : ℝ → Bodies E}

theorem Total.at_angle (H : Total M T q v) (hc : C.k = kappa M)
    (he : C.e ≤ M.energyOf (q 0) (v 0))
    (hu : u ∈ Ioo 0 (2*π)) (ht : C.elapsed u = T) :
    C.radius u ^ 2 ≤ M.spread (q 0) ∧
    (M.spread (q 0)+C.radius u^2)*C.velocity u ≤
      2*C.radius u*M.inward (q 0) (v 0) := by
  obtain ⟨W,hw,A⟩ := H.scalar
  have hk : ∀ t ∈ Ioo 0 T, ordinary (q t) → C.k ≤
      (M.spread (v t)/2-M.energyOf (q 0) (v 0))*√(M.spread (q t)) := by
    intro t h hg
    rw [hc,← H.conservation (Ioo_subset_Ico_self h) hg]
    simp only [Masses.energyOf,sub_sub_cancel]
    exact minimum M hg
  have h : C.Reach T u := ⟨hu,ht.le⟩
  have h₁ := Arc.compare A he hk h
  have h₂ := Arc.J_nonneg A he hk h
  have hz : C.time T u = 0 := sub_eq_zero.mpr ht.symm
  rw [hz] at h₁
  rw [Arc.J,hz,hw] at h₂
  exact ⟨h₁,by unfold Masses.inward; linarith only [h₂]⟩

/-- Exclusion in physical time. This statement uses neither a direct fall
nor an assumption of nonnegative energy. -/
theorem Total.excluded_interval (H : Total M T q v) (hc : C.k = kappa M)
    (he : C.e ≤ M.energyOf (q 0) (v 0)) (hθ : θ ∈ Ioo 0 π)
    (hi : M.spread (q 0) ≤ C.radius θ ^ 2) :
    T ≤ C.elapsed θ ∨ C.period - C.elapsed θ ≤ T := by
  by_contra! hn
  rw [← C.other_time] at hn
  obtain ⟨u,hu,ht⟩ := intermediate_value_Ioo
    (show θ ≤ 2*π-θ by linarith only [hθ.2]) C.elapsed_cont.continuousOn
    (show T ∈ Ioo _ _ from hn)
  have hu' : u ∈ Ioo 0 (2*π) :=
    ⟨hθ.1.trans hu.1,hu.2.trans (sub_lt_self _ hθ.1)⟩
  have hp := C.radius_pos (show θ ∈ Ioo 0 (2*π) from ⟨hθ.1,by linarith only [hθ.2,pi_pos]⟩)
  exact (pow_lt_pow_left₀ (C.middle_larger hθ hu) hp.le (by decide : 2 ≠ 0)).not_ge
    ((H.at_angle hc he hu' ht).1.trans hi)

end Sundman
open Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {C : Arc} {T u θ : ℝ} {Q V : Bodies E} {b : E}

theorem Collapse.at_angle (H : Collapse M Q b T V) (hc : C.k = kappa M)
    (he : C.e ≤ M.energyOf Q V) (hu : u ∈ Ioo 0 (2*π)) (ht : C.elapsed u = T) :
    C.radius u ^ 2 ≤ M.spread Q ∧
    (M.spread Q+C.radius u^2)*C.velocity u ≤ 2*C.radius u*M.inward Q V := by
  obtain ⟨_,q,v,h,rfl,rfl⟩ := H
  exact (of_fall h).at_angle hc he hu ht

theorem Collapse.excluded_interval (H : Collapse M Q b T V) (hc : C.k = kappa M)
    (he : C.e ≤ M.energyOf Q V) (hθ : θ ∈ Ioo 0 π)
    (hi : M.spread Q ≤ C.radius θ ^ 2) :
    T ≤ C.elapsed θ ∨ C.period - C.elapsed θ ≤ T := by
  obtain ⟨_,q,v,h,rfl,rfl⟩ := H
  exact (of_fall h).excluded_interval hc he hθ hi

end ThreeBody
