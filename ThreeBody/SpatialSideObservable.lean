module

public import ThreeBody.SpatialSideFlight

/-! # Continuing any analytic position observable through a binary -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
open Signal (Branched analytic_series translated)
variable {F : Set ℝ} {Q W : Triple3} {h : Triple3 → ℝ} {w : ℕ → Sphere}

lemma analytic_reading (M : Masses) (P V : Triple3) (x : Sphere) (hx : 0 < x.2.2) :
    AnalyticAt ℝ (fun v => restoreAt M P V (stamp v) (projected M v)) x := by
  have hu : AnalyticAt ℝ (fun p : Sphere => p.2.2⁻¹ • p.1) x :=
    ContDiffAt.analyticAt ((contDiffAt_snd.snd.inv hx.ne').smul contDiffAt_fst)
  have hp : AnalyticAt ℝ (projected M) x := (Signal.analytic_position M _).comp hu
  have ht := Signal.stamp_analytic x hx
  apply ContDiffAt.analyticAt
  have h₁ : ContDiffAt ℝ ⊤ (projected M) x := hp.contDiffAt
  have h₂ : ContDiffAt ℝ ⊤ stamp x := ht.contDiffAt
  unfold restoreAt shiftBy diag
  fun_prop

lemma chart (H : Formula M P V w f) (ht : t ∈ events w)
    (ha : ∀ y, AnalyticAt ℝ h y) : Branched (fun y => h (f y)) t := by
  obtain ⟨u,hu,rfl⟩ := ht
  have hu' : |u| < 1 := abs_lt.mpr hu
  have hh (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
      AnalyticAt ℝ (fun y => stamp (evaluate w y)) x :=
    (Signal.stamp_analytic _ (H.disk.positive x (abs_lt.mpr hx))).comp
      (analytic_series H.disk (abs_lt.mpr hx))
  have hc : ContinuousOn (fun y => stamp (evaluate w y)) (Ioo (-1:ℝ) 1) :=
    fun y hy => (hh y hy).continuousAt.continuousWithinAt
  refine Signal.branched_of_clock (φ:=fun y => stamp (evaluate w y)) (x:=u)
    (isOpen_Ioo.mem_nhds hu) hc H.disk.clock (hh u hu) ?_
  have hs : AnalyticAt ℝ (readPosition M P V w) u :=
    (analytic_reading M P V _ (H.disk.positive u hu')).comp (analytic_series H.disk hu')
  apply ((ha _).comp hs).congr
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
  exact congrArg h (H.position v (abs_lt.mpr hv))

theorem analytic_clock (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P)
    (ht : t ∈ D) (ha : ∀ y, AnalyticAt ℝ h y) : Branched (fun y => h (f y)) t := by
  obtain ⟨g,hg⟩ := spatial_series M P V ho
  obtain ⟨hd,he⟩ := H.unique hg.maximal
  obtain ⟨n,hn,hm,hg'⟩ := chart hg (hd ▸ ht) ha
  refine ⟨n,hn,hm,hg'.congr ?_⟩
  have hw := H.flight.isOpen.mem_nhds ht
  rw [←translated hm t] at hw
  exact (show ∀ᶠ u : ℝ in 𝓝 0, t+u^n ∈ D from hw).mono fun u hu =>
    congrArg h (he hu).symm

end ThreeBody.Space.Sides
