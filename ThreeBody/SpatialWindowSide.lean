module

public import ThreeBody.SpatialWindowSign

/-! # Which of three observation dates maximizes an analytic difference -/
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

variable {p₁ p₂ : ℝ → ℝ}

lemma compare_right (hp : AnalyticAt ℝ p₁ 0) (hq : AnalyticAt ℝ p₂ 0) :
    (∀ᶠ u in 𝓝[>] (0:ℝ), p₁ u ≤ p₂ u) ∨ (∀ᶠ u in 𝓝[>] (0:ℝ), p₂ u ≤ p₁ u) := by
  have he : AnalyticAt ℝ (fun u => p₂ u-p₁ u) 0 := hq.sub hp
  simpa only [sub_nonneg,sub_nonpos] using right_sign he

lemma edge (h : AnalyticAt ℝ p₁ 0) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ u ∈ Icc 0 d, p₁ u≤p₁ 0 ∨ p₁ u≤p₁ d := by
  filter_upwards [one_side h,self_mem_nhdsWithin] with d hd hf
  have hh : 0≤d := le_of_lt hf
  intro u hu
  rcases hd with h₁|h₁
  · exact Or.inr (h₁ hu (right_mem_Icc.mpr hh) hu.2)
  exact Or.inl (h₁ (left_mem_Icc.mpr hh) hu hu.1)

lemma reverse (h : AnalyticAt ℝ p₁ 0) :
    AnalyticAt ℝ (fun u => p₁ (-u)) 0 :=
  h.comp_of_eq (f:=fun u : ℝ => -u) analyticAt_id.neg (by simp)

def Side (e : ℝ) := e=1 ∨ e= -1

lemma both_edges (h : AnalyticAt ℝ p₁ 0) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ u : ℝ, |u|≤d →
      p₁ u ≤ p₁ 0 ∨ p₁ u ≤ p₁ d ∨ p₁ u ≤ p₁ (-d) := by
  filter_upwards [edge h,edge (reverse h)] with d ha hb
  intro u hu
  have hx := abs_le.mp hu
  rcases le_total 0 u with hp|hp
  · exact (ha u ⟨hp,hx.2⟩).imp_right Or.inl
  have hf := hb (-u) ⟨neg_nonneg.mpr hp,neg_le.mp hx.1⟩
  simp only [neg_neg,neg_zero] at hf
  exact hf.imp_right Or.inr

/-- One choice of center or endpoint works at every sufficiently small
radius. When the function has a minimum at zero an endpoint suffices. -/
theorem fixed_side (h : AnalyticAt ℝ p₁ 0) :
    ∃ e, (Side e ∨ e=0) ∧ ((∀ u, p₁ 0≤p₁ u) → Side e) ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ u : ℝ, |u|≤d → p₁ u≤p₁ (e*d) := by
  have hx : ∃ e, Side e ∧ ∀ᶠ d in 𝓝[>] (0:ℝ),
      p₁ d ≤ p₁ (e*d) ∧ p₁ (-d) ≤ p₁ (e*d) := by
    rcases compare_right h (reverse h) with ha|ha
    · refine ⟨-1,Or.inr rfl,?_⟩
      filter_upwards [ha] with d hd
      simpa only [neg_one_mul,le_refl,and_true] using hd
    refine ⟨1,Or.inl rfl,?_⟩
    filter_upwards [ha] with d hd
    simpa only [one_mul,le_refl,true_and] using hd
  obtain ⟨e,he,hg⟩ := hx
  have ha : AnalyticAt ℝ (fun d => p₁ (e*d)) 0 :=
    h.comp_of_eq (f:=fun d : ℝ => e*d) (analyticAt_const.mul analyticAt_id) (by simp)
  have hlow : (∀ᶠ d in 𝓝[>] (0:ℝ), p₁ 0 ≤ p₁ (e*d)) ∨
      ((¬ ∀ u, p₁ 0≤p₁ u) ∧ ∀ᶠ d in 𝓝[>] (0:ℝ), p₁ (e*d) ≤ p₁ 0) := by
    by_cases hm : ∀ u, p₁ 0≤p₁ u
    · exact Or.inl (Eventually.of_forall fun _ => hm _)
    exact (compare_right (analyticAt_const (v:=p₁ 0)) ha).imp_right (fun k => ⟨hm,k⟩)
  rcases hlow with hl|⟨hn,hl⟩
  · refine ⟨e,Or.inl he,fun _ => he,?_⟩
    filter_upwards [hl,hg,both_edges h] with d hd hg' hh
    intro u hu
    rcases hh u hu with hw|hw|hw
    · exact hw.trans hd
    · exact hw.trans hg'.1
    exact hw.trans hg'.2
  refine ⟨0,Or.inr rfl,fun k => (hn k).elim,?_⟩
  filter_upwards [hl,hg,both_edges h] with d hd hg' hh
  intro u hu
  rw [zero_mul]
  rcases hh u hu with hw|hw|hw
  · exact hw
  · exact hw.trans (hg'.1.trans hd)
  exact hw.trans (hg'.2.trans hd)

end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
