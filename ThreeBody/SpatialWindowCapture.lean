module

public import ThreeBody.SpatialWindowSide

/-! # An exact observation date on a shrinking physical window -/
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

/-- A symmetric physical time window around the observation. -/
def Dates (t δ : ℝ) : Set ℝ := {s | |s-t| ≤ δ}

lemma center_mem (hd : 0 ≤ b) : t∈Dates t b := by
  simp only [Dates,mem_ofPred_eq,sub_self,abs_zero,hd]

lemma endpoint_mem (hd : 0 ≤ b) (he : Side e ∨ e=0) :
    t+e*b ∈ Dates t b := by
  rcases he with (h|h)|h <;>
    simp [Dates,h,abs_of_nonneg hd,hd]

lemma cube_exists (a : ℝ) : ∃ u : ℝ, u^3=a := by
  rcases lt_trichotomy 0 a with h|h|h
  · obtain ⟨v,_,hv⟩ := positive_cube h
    exact ⟨v,hv⟩
  · exact ⟨0,by simp [←h]⟩
  obtain ⟨v,_,hv⟩ := positive_cube (neg_pos.mpr h)
  exact ⟨-v,by rw [neg_pow, hv];norm_num⟩

/-- A fixed choice of center or one of the two endpoints attains the
largest absolute gap on every sufficiently short closed window.
When the central readings agree, an endpoint can always be chosen. -/
theorem capture (hp : AnalyticAt ℝ (chart p₁ t) 0)
    (hq : AnalyticAt ℝ (chart p₂ t) 0) :
    ∃ e : ℝ, (Side e ∨ e=0) ∧ (p₁ t=p₂ t → Side e) ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ s ∈ Dates t δ,
        |p₁ s-p₂ s| ≤ |p₁ (t+e*δ)-p₂ (t+e*δ)| := by
  let k := fun u => (chart p₁ t u-chart p₂ t u)^2
  have hk : AnalyticAt ℝ k 0 := (hp.sub hq).pow 2
  obtain ⟨e,he,hd,hw⟩ := fixed_side hk
  refine ⟨e,he,fun ha => hd (fun u => ?_),?_⟩
  · simp only [k,chart,zero_pow (by decide : 3≠0),add_zero,ha,sub_self,
      zero_pow (by decide : 2≠0)]
    exact sq_nonneg _
  obtain ⟨r,hr,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hw
  have hm : StrictMono (fun x : ℝ => x^3) := (show Odd 3 by decide).strictMono_pow
  filter_upwards [Ioo_mem_nhdsGT (pow_pos (show 0<r from hr) 3)] with δ hδ
  intro s hs
  obtain ⟨d,hd,h₀⟩ := positive_cube hδ.1
  have h₁ : d<r := hm.lt_iff_lt.mp (h₀.trans_lt hδ.2)
  obtain ⟨u,hu⟩ := cube_exists (s-t)
  have h₂ : |u| ≤ d := by
    apply hm.le_iff_le.mp
    rw [←abs_pow,hu,h₀]
    exact hs
  have h₃ : e^3=e := by rcases he with (h|h)|h <;> norm_num [h]
  have hh : k u ≤ k (e*d) := hg ⟨hd,h₁⟩ u h₂
  rw [←sq_le_sq]
  simpa only [k,chart,hu,add_sub_cancel,mul_pow,h₃,h₀] using hh

end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
