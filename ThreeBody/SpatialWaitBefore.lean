module

public import ThreeBody.SpatialWaitCompare

/-! # A visit before a physical deadline is a measurable event -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Wait
open Variation Spacing Tube MeasureTheory
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
open Tilt (mass)

/-- A distance threshold crossed strictly before the specified physical time. -/
def before (φ : ℝ → ℝ) (T R : ℝ) : Set ℝ :=
  {k | |k| ≤ 1/100 ∧ ∃ D f, MaximalFlight mass Tilt.initial (Tilt.velocity (φ k) k) D f ∧
    ∃ t ≥ 0, t < T ∧ t ∈ D ∧ lengthAt f t < R}

lemma restricted (φ : ℝ → ℝ) (T R : ℝ) : before φ T R ⊆ close φ R := by
  rintro k ⟨hk,D,f,run,t,ht,_,hd,hr⟩
  exact ⟨hk,D,f,run,t,ht,hd,hr⟩

lemma finite_before (φ : ℝ → ℝ) (T R : ℝ) : volume (before φ T R) ≠ ⊤ :=
  ne_top_of_le_ne_top (close_finite φ R) (measure_mono (restricted φ T R))

theorem regular_visit (H : Curve φ) (hk : k ∈ before φ T R) :
    ∃ F : Sweep (φ k) k, ∃ s ≥ 0, F.α s < T ∧ F.radius s < R := by
  obtain ⟨hs,D,f,run,t,ht,hu,_,hl⟩ := hk
  have F : Trial (φ k) k D f := ⟨run,H.fast k,hs⟩
  obtain ⟨α,hα⟩ := F.exists_ray
  let G : Sweep (φ k) k := ⟨D,f,α,F,hα⟩
  obtain ⟨s,hs',rfl⟩ := reach G ht
  exact ⟨G,s,hs',hu,hl⟩

lemma neighborhood (H : Curve φ) (hk : k ∈ before φ T R) :
    ∃ δ > (0:ℝ), ∀ l, |k-l| ≤ δ → ∀ G : Sweep (φ l) l,
      ∃ t ≥ 0, t < T ∧ t ∈ G.D ∧ lengthAt G.f t < R := by
  obtain ⟨F,s,hs,ht,hr⟩ := regular_visit H hk
  have hf := hsmall.const_mul (runway (slope (φ k)) s)
  have hg := hf.mul_const s
  rw [mul_zero] at hf
  rw [mul_zero,zero_mul] at hg
  obtain ⟨d,hd,hl,hu⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    ((hf.eventually (gt_mem_nhds (sub_pos.mpr hr))).and
     (hg.eventually (gt_mem_nhds (sub_pos.mpr ht))))).exists
  refine ⟨d,hd,?_⟩
  intro l hh G
  obtain ⟨h₁,h₂⟩ := finite_control H F G hs hd hh
  have hn := G.ray.nonneg hs
  refine ⟨G.α s,hn,?_,(G.duration hn).1,?_⟩
  · linarith only [(abs_le.mp h₂).1,hu]
  change G.radius s < R
  linarith only [(abs_le.mp h₁).1,hl]

theorem measurable_before (H : Curve φ) (T R : ℝ) : MeasurableSet (before φ T R) := by
  let I := Icc (-(1/100:ℝ)) (1/100)
  have he : before φ T R = I ∩ interior (Iᶜ ∪ before φ T R) := by
    ext k
    constructor
    · intro hk
      refine ⟨abs_le.mp hk.1,mem_interior_iff_mem_nhds.mpr ?_⟩
      obtain ⟨d,hd,hf⟩ := neighborhood H hk
      refine Metric.mem_nhds_iff.mpr ⟨d,hd,?_⟩
      intro l hl
      by_cases hs : l ∈ I
      · obtain ⟨G⟩ := H.pull (abs_le.mpr hs)
        have hu : |k-l| ≤ d := by rw [←Real.dist_eq,dist_comm];exact (Metric.mem_ball.mp hl).le
        exact Or.inr ⟨G.trial.small,G.D,G.f,G.trial.run,hf l hu G⟩
      exact Or.inl hs
    rintro ⟨hi,ho⟩
    exact (interior_subset ho).resolve_left (fun h => h hi)
  rw [he]
  exact measurableSet_Icc.inter isOpen_interior.measurableSet

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
