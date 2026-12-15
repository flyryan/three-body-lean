module

public import ThreeBody.SpaceFlyoutShiftResponse
public import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Pass through exact contact inputs by continuity of the launch map -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
/-- The interval where the unchanged polynomial budgets apply. -/
def narrow := Icc (-(1/100000) : ℝ) (1/100000)

theorem narrow_iff : k ∈ narrow ↔ |k| ≤ 1/100000 := abs_le.symm

lemma narrow_subset : narrow ⊆ Icc (-(1/100) : ℝ) (1/100) :=
  Icc_subset_Icc (by norm_num) (by norm_num)

/-- For fixed p the missing velocities are contained in a convergent
sequence and its limit. We can omit all of them in a closed estimate. -/
theorem extend_bound (hp : 1 ≤ p) {E : ℝ → ℝ} (hc : ContinuousOn E narrow)
    (h : ∀ {k : ℝ} {D : Set ℝ} {f : ℝ → Triple3}, Arc p k D f → E k ≤ c)
    (hk : |k| ≤ 1/100000) : E k ≤ c := by
  let g := Curve.constant hp
  let U := Ioo (-(1/100000) : ℝ) (1/100000)
  let K := U ∩ g.spectrumᶜ
  have cl : _root_.closure U = narrow := closure_Ioo (by norm_num)
  have ht : g.spectrum.Countable := (Set.countable_range g.contact).insert g.tuned
  have hu : U ⊆ _root_.closure K := by
    have h₀ := (show IsOpen U from isOpen_Ioo).inter_closure
      (t:=g.spectrumᶜ)
    rwa [(ht.dense_compl ℝ).closure_eq,inter_univ] at h₀
  have hh : _root_.closure K = narrow := by
    apply Subset.antisymm
    · exact (closure_mono (inter_subset_left (s:=U) (t:=g.spectrumᶜ))).trans cl.subset
    rw [← cl]
    exact closure_minimal hu isClosed_closure
  have hv : ∀ x ∈ K, E x ≤ (fun _ : ℝ => c) x := by
    intro x hx
    have he : x ∈ narrow := Ioo_subset_Icc_self hx.1
    obtain ⟨F⟩ := g.pull (k:=x) (abs_le.mpr (narrow_subset he))
    obtain ⟨a,ha,hf⟩ := (g.positive_gap F).mpr hx.2
    exact h ⟨F.trial,narrow_iff.mp he,fun {_} h₁ => ha.trans_le (hf _ h₁)⟩
  exact le_on_closure hv (hh.symm ▸ hc) continuousOn_const (x:=k)
    (by rw [hh]; exact narrow_iff.mpr hk)

lemma target_continuous (hp : 1 ≤ p) : ContinuousOn (target p) narrow :=
  (Curve.constant hp).limit.continuous.mono narrow_subset

end Tidal.Shooting.Shift

end ThreeBody.Space
