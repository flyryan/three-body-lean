module

public import ThreeBody.SpatialWaitBefore

/-! # Bounding the delay between a visit and its detection at a minimum -/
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

lemma before_flight (H : Curve φ) {D : Set ℝ} {f : ℝ → Triple3} (hk : |k| ≤ 1/100)
    (run : MaximalFlight mass Tilt.initial (Tilt.velocity (φ k) k) D f) :
    k ∈ before φ T R ↔ ∃ t ≥ 0, t < T ∧ t ∈ D ∧ lengthAt f t < R := by
  constructor
  · intro hn
    have F : Trial (φ k) k D f := ⟨run,H.fast k,hk⟩
    obtain ⟨α,hα⟩ := F.exists_ray
    obtain ⟨d,hd,hf⟩ := neighborhood H hn
    exact hf k (by simpa using hd.le) ⟨D,f,α,F,hα⟩
  exact fun hn => ⟨hk,D,f,run,hn⟩

lemma next_date {p : ℝ} (F : Sweep p k) (ht : 0 ≤ t) :
    ∃ n, t ≤ F.date n ∧ F.date n ≤ t+10 := by
  have hx : ∃ n, t ≤ F.date n := (F.increasing_time.eventually (eventually_ge_atTop t)).exists
  refine ⟨Nat.find hx,Nat.find_spec hx,?_⟩
  cases h : Nat.find hx with
  | zero =>
    have hu := (F.date_range 0).2
    norm_num at hu
    linarith
  | succ n =>
    have hl : F.date n < t :=
      lt_of_not_ge (Nat.find_min hx (show n < Nat.find hx by omega))
    have hn := time_gap F n
    linarith

/-- A visit followed by a later pericenter cannot be hidden between
samples. At worst one has to wait ten more physical time units. -/
lemma witness {p : ℝ} (F : Sweep p k) (hR : R ≤ 1) (ht : 0 ≤ t)
    (hu : lengthAt F.f t < R) :
    ∃ n, F.date n ≤ t+10 ∧ lengthAt F.f (F.date n) < R := by
  obtain ⟨n,hn,he⟩ := next_date F ht
  obtain ⟨u,hx,hl⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (ht.trans hn))
    (show ContinuousOn (lengthAt F.f) (Icc 0 (F.date n)) from fun _ h =>
      (F.trial.leg.length_cont h.1).continuousWithinAt)
  have hh : lengthAt F.f u < R := lt_of_le_of_lt
    (hl (show t ∈ Icc 0 (F.date n) from ⟨ht,hn⟩)) hu
  rcases hx.1.eq_or_lt with h₀|h₀
  · rw [←h₀,F.release] at hh
    exact (hR.not_gt hh).elim
  rcases hx.2.eq_or_lt with h₁|h₁
  · exact ⟨n,he,by rwa [←h₁]⟩
  have hm : IsLocalMin (lengthAt F.f) u :=
    (eventually_mem_set.mpr (Icc_mem_nhds h₀ h₁)).mono fun _ h => hl h
  obtain ⟨m,rfl⟩ := (F.all_dates h₀).mp hm
  exact ⟨m,h₁.le.trans he,hh⟩

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
