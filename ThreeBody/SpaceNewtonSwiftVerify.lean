module

public import ThreeBody.SpaceNewtonSwiftCheck

/-! # Faster acceptance implies the original unmodified physical-time certificate. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

open Local
namespace Swift
variable {p q : Coeff} {a b c : ℤ} {i j : ℕ}

open Enclosures (Problem)
variable {P₀ : Problem} {gs : List Panel} {h₀ : P₀.Valid}
  {T γ eQ eV : ℚ} {B₁ : Box}

def verify (p : Problem) (T γ eQ eV : ℚ) (gs : List Panel) : Option Box :=
  if p.Valid ∧ 0 < γ ∧ !gs.isEmpty ∧ gs.all (fun g => decide (γ ≤ g.gap)) then do
    let v ← walk (laws p) (origin p) gs
    if v.time = T ∧ v.eq < eQ ∧ v.ev < eV then return v else none
  else none

/-- The target, laws, trajectory, panels, radii, and accepted endpoint
are identical. No extra hypothesis on the trajectory is needed. -/
theorem verify_ok (hc : verify P₀ T γ eQ eV gs = some B₁) :
    Newton.verify P₀ T γ eQ eV gs = some B₁ := by
  unfold verify at hc
  unfold Newton.verify
  split at hc
  next hh =>
    rw [ite_eq_left hh]
    obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp hc
    exact Option.bind_eq_some_iff.mpr ⟨v,walk_ok hv,he⟩
  contradiction

theorem physical (H : P₀.Flight h₀ D F)
    (hc : verify P₀ T γ eQ eV gs = some B₁) :
    Forecast D F B₁ T γ eQ eV :=
  Newton.verify_ok H (verify_ok hc)

end Swift

end Newton

end ThreeBody.Space
