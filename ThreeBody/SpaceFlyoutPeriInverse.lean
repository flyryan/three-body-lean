module

public import ThreeBody.SpaceFlyoutPeriMap

/-! # Exactly two launches for each sufficiently small positive measured distance -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open Tidal.Shooting.Slow
namespace Tidal.Shooting.Depth
variable {D : Set ℝ} {f : ℝ → Triple3} {φ : ℝ → ℝ}
  {n m b : ℕ} {h j r H J R p k l q s t x y d e δ a A u v c : ℝ}
/-- The upper endpoint is (199/20000)² / 4, expressed in units of the
initial BC length, which is one. -/
def cap : ℝ := 39601/1600000000

namespace Pass

variable (i : Pass) (g : Curve φ)

def aim (g : Curve φ) (d : ℝ) (hd : |d| ≤ 199/20000) : ℝ :=
  (i.unique g hd).exists.choose

lemma aims (hd : |d| ≤ 199/20000) :
    |i.aim g d hd| ≤ 1/100 ∧ i.map φ (i.aim g d hd) = d :=
  (i.unique g hd).exists.choose_spec

lemma iff_aim (hd : |d| ≤ 199/20000) (hk : |k| ≤ 1/100) :
    i.map φ k = d ↔ k = i.aim g d hd :=
  ⟨fun h => (i.unique g hd).unique ⟨hk,h⟩ (i.aims g hd),by
    rintro rfl;exact (i.aims g hd).2⟩

theorem stability (hd : |d| ≤ 199/20000) (he : |e| ≤ 199/20000) (h : e ≤ d) :
    125/126*(d-e) ≤ i.aim g d hd-i.aim g e he ∧
    i.aim g d hd-i.aim g e he ≤ 125/124*(d-e) := by
  obtain ⟨ht,Ht⟩ := i.aims g hd
  obtain ⟨hu,Hu⟩ := i.aims g he
  have hh : i.aim g e he ≤ i.aim g d hd := by
    by_contra! hlt
    have hx := i.strict g (abs_le.mp ht) (abs_le.mp hu) hlt
    rw [Ht,Hu] at hx
    exact not_lt.mpr h hx
  have hq := i.slope g ht hu hh
  rw [Ht,Hu] at hq
  constructor <;> linarith only [hq.1,hq.2]

def center (g : Curve φ) := i.aim g 0 (by norm_num)

lemma center_zero : i.map φ (i.center g) = 0 := (i.aims g (by norm_num : |(0:ℝ)| ≤ 199/20000)).2
lemma center_in : |i.center g| ≤ 1/100 := (i.aims g (by norm_num : |(0:ℝ)| ≤ 199/20000)).1

theorem at_zero (F : Sweep (φ k) k) : i.distance F = 0 ↔ k = i.center g := by
  rw [i.distance_eq,div_eq_zero_iff,or_iff_left (by norm_num : (4:ℝ) ≠ 0),sq_eq_zero_iff]
  exact i.iff_aim g (by norm_num) F.trial.small

/-- Both orientation branches refer to the same pass at the same prescribed
speed or total energy. All measurements concern the actual Newtonian flight. -/
theorem two (hr : 0 < r) (hu : r ≤ cap) :
    ∃ a b : ℝ, |a| ≤ 1/100 ∧ |b| ≤ 1/100 ∧ a < i.center g ∧ i.center g < b ∧
      i.map φ a = -(2*√r) ∧ i.map φ b = 2*√r ∧
      (∃ F : Sweep (φ a) a, i.distance F = r) ∧
      (∃ F : Sweep (φ b) b, i.distance F = r) ∧
      (∀ k, ∀ F : Sweep (φ k) k, i.distance F = r ↔ k = a ∨ k = b) := by
  let d := 2*√r
  have hd : 0 < d := by unfold d;positivity
  have hs : d^2 = 4*r := by unfold d;rw [mul_pow,Real.sq_sqrt hr.le];ring
  have he : |d| ≤ 199/20000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs,hs]
    unfold cap at hu
    linarith only [hu]
  have hf : |-d| ≤ 199/20000 := by rwa [abs_neg]
  let a := i.aim g (-d) hf
  let b := i.aim g d he
  obtain ⟨ha,h₁⟩ := i.aims g hf
  obtain ⟨hb,h₂⟩ := i.aims g he
  have hl := (i.stability g (by norm_num : |(0:ℝ)| ≤ 199/20000) hf (by linarith only [hd])).1
  have hh := (i.stability g he (by norm_num : |(0:ℝ)| ≤ 199/20000) hd.le).1
  have hm (t : ℝ) (F : Sweep (φ t) t) : i.distance F = r ↔ t = a ∨ t = b := by
    rw [i.distance_eq]
    change i.map φ t^2/4 = r ↔ t = i.aim g (-d) hf ∨ t = i.aim g d he
    rw [←i.iff_aim g hf F.trial.small,←i.iff_aim g he F.trial.small,
      div_eq_iff (by norm_num : (4:ℝ) ≠ 0),mul_comm r,←hs,sq_eq_sq_iff_eq_or_eq_neg,or_comm]
  obtain ⟨F⟩ := g.pull ha
  obtain ⟨G⟩ := g.pull hb
  refine ⟨a,b,ha,hb,?_,?_,h₁,h₂,⟨F,(hm a F).mpr (Or.inl rfl)⟩,
    ⟨G,(hm b G).mpr (Or.inr rfl)⟩,hm⟩
  · unfold a center;linarith only [hl,hd]
  · unfold b center;linarith only [hh,hd]

end Pass

end Tidal.Shooting.Depth

end ThreeBody.Space
