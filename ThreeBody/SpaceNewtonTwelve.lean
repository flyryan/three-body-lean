module

public import ThreeBody.SpaceNewtonProblem
public import ThreeBody.SpatialSevenProgram

/-! # The physical time-twelve test on the exact three-dimensional launch -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

open Local
variable {p q : Coeff} {b c : ℤ}

variable {U Vₚ W : Vec} {l l₁ l₂ : Lines} {R : ℕ}

variable {L : Law} {J : Whole} {r δ ε η : ℚ}

open Search
variable {g : Panel} {B₀ B₁ : Box}

open Enclosures (Problem)
variable {P₀ : Problem} {gs : List Panel} {h₀ : P₀.Valid}
  {T γ eQ eV : ℚ}

open Enclosures.TestFlight (problem)

/-- This test accepts any nonempty sequence with positive span clearance,
the right final time, and both of the requested terminal error limits. -/
def verify (p : Problem) (T γ eQ eV : ℚ) (gs : List Panel) : Option Box :=
  if p.Valid ∧ 0 < γ ∧ !gs.isEmpty ∧ gs.all (fun g => decide (γ ≤ g.gap)) then do
    let v ← evaluate p gs
    if v.time = T ∧ v.eq < eQ ∧ v.ev < eV then return v else none
  else none

structure Verified (p : Problem) (gs : List Panel) (T γ eQ eV : ℚ) (v : Box) : Prop where
  start : p.Valid
  pos : 0 < γ
  nonempty : gs ≠ []
  min : ∀ g ∈ gs, γ ≤ g.gap
  ok : evaluate p gs = some v
  time : v.time = T
  posError : v.eq < eQ
  speed : v.ev < eV

lemma verified (hv : verify P₀ T γ eQ eV gs = some B₁) :
    Verified P₀ gs T γ eQ eV B₁ := by
  unfold verify at hv
  split at hv
  next h =>
    obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp hv
    split at he
    next ht =>
      cases he
      exact ⟨h.1,h.2.1,by simpa using h.2.2.1,
        by simpa using h.2.2.2,hv,ht.1,ht.2.1,ht.2.2⟩
    contradiction
  contradiction

def Forecast (D : Set ℝ) (F : ℝ → Triple3) (b : Box) (T γ eQ eV : ℚ) : Prop :=
  (∀ t ∈ uIcc 0 (T:ℝ), t ∈ D ∧ Apart (F t) γ) ∧
  ‖F T - realize b.q‖ < (eQ:ℝ) ∧
  ‖deriv F T - realize b.v‖ < (eV:ℝ)

theorem verify_ok (H : P₀.Flight h₀ D F)
    (hv : verify P₀ T γ eQ eV gs = some B₁) : Forecast D F B₁ T γ eQ eV := by
  have hc := verified hv
  have he := evaluation H hc.ok
  rw [Forecast,←hc.time]
  exact ⟨fun _ ht => range_ok H hc.ok hc.nonempty hc.min ht,
    he.close.1.trans_lt (by exact_mod_cast hc.posError),he.close.2.trans_lt (by exact_mod_cast hc.speed)⟩

/-- All constants, including the input, are fixed in this checker.
The proposed polynomial list is the sole argument. -/
def twelve (gs : List Panel) : Option Box :=
  verify (problem 1) 12 (841/100000) (6/10^24) (4/10^23) gs

theorem twelve_ok (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 1) D F)
    (hv : twelve gs = some B₁) :
    (∀ t ∈ Icc (0:ℝ) 12, t ∈ D ∧ Apart (F t) (841/100000)) ∧
    ‖F 12 - realize B₁.q‖ < (6:ℝ)/10^24 ∧
    ‖deriv F 12 - realize B₁.v‖ < (4:ℝ)/10^23 := by
  have hf : (problem 1).Flight (Enclosures.TestFlight.valid 1) D F :=
    (Enclosures.TestFlight.flight_iff _ _ _).mpr (by simpa using H)
  have he := verify_ok hf (show verify (problem 1) 12 (841/100000) (6/10^24) (4/10^23) gs =
    some B₁ from hv)
  unfold Forecast at he
  push_cast at he
  rwa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 12)] at he

end Newton

end ThreeBody.Space
