module

public import ThreeBody.SpatialSignalProjection
public import ThreeBody.SpaceFlyoutCoulombContinuity

/-! # The physical moment of inertia is analytic after a local power substitution -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open Tidal.LongRange (inertiaAt)
variable {M N : Masses} {X Y V W : Triple3} {a : ℕ → Sphere}
  {D F : Set ℝ} {f g : ℝ → Triple3} {x t : ℝ}

lemma recording (h : Formula M X V a f) (ht : t ∈ events a) :
    Branched (inertiaAt M f) t := by
  obtain ⟨u,hu,rfl⟩ := ht
  have hu' : |u| < 1 := abs_lt.mpr hu
  have hh (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
      AnalyticAt ℝ (fun y => stamp (evaluate a y)) x :=
    (stamp_analytic _ (h.disk.positive x (abs_lt.mpr hx))).comp
      (analytic_series h.disk (abs_lt.mpr hx))
  have hc : ContinuousOn (fun y => stamp (evaluate a y)) (Ioo (-1:ℝ) 1) :=
    fun y hy => (hh y hy).continuousAt.continuousWithinAt
  refine branched_of_clock (φ:=fun y => stamp (evaluate a y)) (x:=u)
    (isOpen_Ioo.mem_nhds hu) hc h.disk.clock (hh u hu) ?_
  have hs := (projected_analytic M _ (h.disk.positive u hu')).comp
    (analytic_series h.disk hu')
  apply hs.congr
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
  simp only [Function.comp_apply,inertiaAt,←h.position v (abs_lt.mpr hv),
    readPosition,restoreAt,shift_spread]

theorem local_record (h : MaximalFlight M X V D f) (ho : Sundman.ordinary X)
    (ht : t ∈ D) : Branched (inertiaAt M f) t := by
  obtain ⟨g,hg⟩ := spatial_series M X V ho
  obtain ⟨hd,he⟩ := h.unique hg.maximal
  obtain ⟨n,hn,hm,ha⟩ := recording hg (hd ▸ ht)
  refine ⟨n,hn,hm,ha.congr ?_⟩
  have hw := h.flight.isOpen.mem_nhds ht
  rw [← translated hm t] at hw
  exact (show ∀ᶠ u : ℝ in 𝓝 0, t+u^n ∈ D from hw).mono fun u hu =>
    congrArg M.spread (he hu).symm

end ThreeBody.Space.Signal
