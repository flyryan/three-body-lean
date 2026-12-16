module

public import ThreeBody.SpatialWindowTransfer

/-! # Three size measurements preserve a finite family of histories on short windows -/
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

/-- Keep both endpoints. Also keep the center if the candidate values
there differ. -/
def Samples (signal : ι → ℝ → ℝ) (t δ : ℝ) : Set ℝ :=
  {s | s=t+δ ∨ s=t-δ ∨ (s=t ∧ ¬∀ i j, signal i t=signal j t)}

lemma inside (signal : ι → ℝ → ℝ) (hd : 0≤b) :
    Samples signal t b ⊆ Dates t b := by
  rintro _ (rfl|rfl|⟨rfl,_⟩)
  · simp [Dates,abs_of_nonneg hd]
  · simp [Dates,sub_eq_add_neg,abs_of_nonneg hd]
  exact center_mem hd

lemma selects {e : ℝ} (he : Side e ∨ e=0) (i j : ι)
    (hc : signal i t=signal j t → Side e) (δ : ℝ) :
    t+e*δ ∈ Samples signal t δ := by
  rcases he with (h|h)|h
  · exact Or.inl (by rw [h,one_mul])
  · exact Or.inr (Or.inl (by rw [h,neg_one_mul,sub_eq_add_neg]))
  refine Or.inr (Or.inr ⟨by rw [h,zero_mul,add_zero],?_⟩)
  intro hw
  have hn := hc (hw i j)
  rcases hn with he|he <;> linarith

theorem preserve [Finite ι] (h : ∀ i, AnalyticAt ℝ (chart (signal i) t) 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ ε : ℝ,
      Enough (Dates t δ) (Samples signal t δ) (fun _ => ε) signal := by
  have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j, ∀ u ∈ Dates t δ,
      ∃ w ∈ Samples signal t δ, |signal i u-signal j u| ≤ |signal i w-signal j w| := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    obtain ⟨e,he,hc,hg⟩ := capture (h i) (h j)
    filter_upwards [hg] with δ hδ
    exact fun u hu => ⟨_,selects he i j hc δ,hδ u hu⟩
  filter_upwards [hh,self_mem_nhdsWithin] with δ hδ hd
  intro ε
  refine ⟨inside signal (le_of_lt hd),?_⟩
  intro i j htest s hs
  obtain ⟨w,hw,hg⟩ := hδ i j s hs
  exact hg.trans (htest w hw)

/-- On any fixed finite list of motions at a shared instant, at most
three size readings retain every guaranteed decision under a uniform
absolute error bound, simultaneously for every value of that bound.
If the proposed sizes at the central date agree, only the two endpoints
are used. The window may depend on the list. -/
theorem finite_list [Finite ι] (xs : ι → Trial t) :
    let p := fun i => (xs i).size
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (∀ s ∈ Dates t δ, ∀ i, s ∈ (xs i).life) ∧
      ∀ ε : ℝ, Enough (Dates t δ) (Samples p t δ) (fun _ => ε) p := by
  let p := fun i => (xs i).size
  have he : ∀ i, AnalyticAt ℝ (chart (p i) t) 0 :=
    fun i => analytic_chart (xs i).valid (regular_launch (xs i).valid) (xs i).inside
  have hi : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, ∀ s ∈ Dates t δ, s∈(xs i).life := by
    rw [eventually_all]
    intro i
    have hm : (xs i).life ∈ 𝓝 t := (xs i).valid.flight.isOpen.mem_nhds (xs i).inside
    obtain ⟨r,hr,hg⟩ := Metric.mem_nhds_iff.mp hm
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
    intro s hs
    apply hg
    rw [Metric.mem_ball,Real.dist_eq]
    exact lt_of_le_of_lt hs hδ.2
  filter_upwards [hi,preserve he] with δ hδ hε
  exact ⟨fun s hs i => hδ i s hs,hε⟩

end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
