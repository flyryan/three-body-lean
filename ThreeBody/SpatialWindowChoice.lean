module

public import ThreeBody.SpatialWindowDecision

/-! # Selecting at most two dates at a specified accuracy -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Measurement

variable {ι : Type*} {signal : ι → ℝ → ℝ}

def Ends (t δ : ℝ) : Set ℝ := {s | s=t+δ ∨ s=t-δ}

def Ordered (p : ι → ℝ → ℝ) (t δ : ℝ) : Prop :=
  ∀ i j k l, |p i t-p j t| < |p k t-p l t| →
    ∀ s ∈ Dates t δ, |p i s-p j s| < |p k (t+δ)-p l (t+δ)|

/-- Over sufficiently short windows, every strict comparison of gaps at
the center still holds between any date and the right endpoint. -/
theorem ordering [Finite ι] (hc : ∀ i, ContinuousAt (signal i) t) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Ordered signal t δ := by
  unfold Ordered
  simp only [eventually_all]
  intro i j k l he
  obtain ⟨z,hz,hz'⟩ := exists_between he
  have h₁ : ∀ᶠ s in 𝓝 t, |signal i s-signal j s| < z :=
    ((hc i).sub (hc j)).abs.eventually (gt_mem_nhds hz)
  have h₂ : ∀ᶠ s in 𝓝 t, z < |signal k s-signal l s| :=
    ((hc k).sub (hc l)).abs.eventually (lt_mem_nhds hz')
  obtain ⟨r,hr,hw⟩ := Metric.mem_nhds_iff.mp (h₁.and h₂)
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hd
  intro s hs
  have hp : t+δ ∈ Metric.ball t r := by
    simpa only [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hd.1] using hd.2
  have hq : s ∈ Metric.ball t r := by
    rw [Metric.mem_ball,Real.dist_eq]
    exact lt_of_le_of_lt hs hd.2
  exact lt_trans (hw hq).1 (hw hp).2

lemma ends_subset (hd : 0≤b) : Ends t b ⊆ Dates t b := by
  rintro _ (rfl|rfl)
  · simp [Dates,abs_of_nonneg hd]
  · simp [Dates,sub_eq_add_neg,abs_of_nonneg hd]

lemma either (hd : 0≤b) (ho : Ordered signal t b) (ε : ℝ)
    (h : Enough (Dates t b) (Samples signal t b) (fun _ => ε) signal) :
    Enough (Dates t b) {t} (fun _ => ε) signal ∨
    Enough (Dates t b) (Ends t b) (fun _ => ε) signal := by
  by_cases ha : ∀ i j, |signal i t-signal j t| ≤ 2*ε →
      ∀ s ∈ Dates t b, |signal i s-signal j s| ≤ 2*ε
  · exact Or.inl ⟨singleton_subset_iff.mpr (center_mem hd),
      fun i j hi => ha i j (hi t (mem_singleton t))⟩
  push Not at ha
  obtain ⟨i,j,hc,s,hs,hw⟩ := ha
  right
  refine ⟨ends_subset hd,?_⟩
  intro k l ht
  refine h.2 k l ?_
  rintro u (e|e|⟨rfl,_⟩)
  · exact ht u (Or.inl e)
  · exact ht u (Or.inr e)
  by_contra! he
  exact (lt_trans hw (ho i j k l (lt_of_le_of_lt hc he) s hs)).not_ge
    (ht _ (Or.inl rfl))

/-- If the uniform noise bound is known when choosing the dates,
either the center alone or both endpoints suffice for every task. -/
theorem at_most_two [Finite ι] (xs : ι → Trial t) :
    let p := fun i => (xs i).size
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (∀ s ∈ Dates t δ, ∀ i, s ∈ (xs i).life) ∧
      ∀ ε : ℝ, Enough (Dates t δ) {t} (fun _ => ε) p ∨
        Enough (Dates t δ) (Ends t δ) (fun _ => ε) p := by
  have hc : ∀ i, ContinuousAt (xs i).size t := fun i =>
    (dilated (xs i).valid.flight (xs i).inside).1.continuousAt
  filter_upwards [finite_list xs,ordering hc,self_mem_nhdsWithin] with δ hδ h hd
  exact ⟨hδ.1,fun ε => either (le_of_lt hd) h ε (hδ.2 ε)⟩

end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
