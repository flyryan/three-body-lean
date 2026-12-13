module

public import ThreeBody.SpaceCertComplete

/-! # A certificate identifies a unique parameter in the physical clock range -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {u t s q T ε : ℝ}
  {l r : ℚ} {N : ℕ}

lemma inside_edge {z : ℝ} (hz : z ∈ Icc (l:ℝ) (r:ℝ)) : |z| ≤ edgeBound l r :=
  abs_le.mpr ⟨(abs_le.mp (edge_left l r)).1.trans hz.1, hz.2.trans (abs_le.mp (edge_right l r)).2⟩

lemma DiskData.continuousOn (D : DiskData v a) (hq : edgeBound l r < 1) :
    ContinuousOn v (Icc (l:ℝ) (r:ℝ)) := by
  let K : NNReal := ⟨3/(1-edgeBound l r)^2, by positivity⟩
  apply LipschitzOnWith.continuousOn (K := K)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,Real.dist_eq]
  change _ ≤ 3 / (1-edgeBound l r)^2 * |x-y|
  exact (D.variation (inside_edge hx) (inside_edge hy) hq).trans_eq (by ring)

lemma DiskData.clock_continuous (D : DiskData v a) (hq : edgeBound l r < 1) :
    ContinuousOn (fun z => stamp (v z)) (Icc (l:ℝ) (r:ℝ)) := by
  have hc := (D.continuousOn hq).snd
  exact (hc.snd.inv₀ (fun x hx =>
    (D.positive x ((inside_edge hx).trans_lt hq)).ne')).mul hc.fst

lemma DiskData.straddle_attains (D : DiskData v a)
    (ho : l < r) (hq : edgeBound l r < 1) (hl : stamp (v l) < T) (hr : T < stamp (v r)) :
    ∃ z : ℝ, |z| < 1 ∧ stamp (v z) = T := by
  have hle : (l:ℝ) ≤ r := by exact_mod_cast ho.le
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hle (D.clock_continuous hq)
    (show T ∈ Icc (stamp (v l)) (stamp (v r)) from ⟨hl.le,hr.le⟩)
  exact ⟨z,(inside_edge hz).trans_lt hq,he⟩

theorem Certificate.attains (H : Certificate a T ε l r N) (D : DiskData v a) :
    ∃ u : ℝ, |u| < 1 ∧ stamp (v u) = T :=
  D.straddle_attains H.order H.inside (H.straddle D).1 (H.straddle D).2

theorem Certificate.unique (H : Certificate a T ε l r N) (D : DiskData v a) :
    ∃! u : ℝ, |u| < 1 ∧ stamp (v u) = T := by
  obtain ⟨w,hw,he⟩ := H.attains D
  exact ⟨w,⟨hw,he⟩,fun _ hz => D.clock.injOn (abs_lt.mp hz.1)
    (abs_lt.mp hw) (hz.2.trans he.symm)⟩

theorem DiskData.certificate_iff (D : DiskData v a) (hε : 0 < ε) :
    (∃ l r : ℚ, ∃ N : ℕ, Certificate a T ε l r N) ↔
      ∃ u : ℝ, |u| < 1 ∧ stamp (v u) = T := by
  constructor
  · rintro ⟨l,r,N,H⟩
    exact H.attains D
  rintro ⟨u,hu,ht⟩
  exact D.complete hu ht hε

end ThreeBody.Space
