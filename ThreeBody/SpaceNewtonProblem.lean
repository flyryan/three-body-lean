module

public import ThreeBody.SpaceNewtonChain
public import ThreeBody.SpatialSpinTest

/-! # Ordinary rational inputs and verified positions and velocities -/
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

def laws (P : Problem) : Law := ⟨P.g*P.a,P.g*P.b,P.g*P.c⟩
def origin (P : Problem) : Box := ⟨0,P.X,P.V,0,0⟩

theorem laws_match (h₀ : P₀.Valid) :
    (laws P₀).Matches (P₀.system h₀).physical := by
  rw [Enclosures.Problem.parameters_ok]
  simp [laws,Law.Matches,Enclosures.Problem.parameters,Exact.Parameters.real]

theorem at_origin (H : P₀.Flight h₀ D F) : At (origin P₀) D F := by
  have ho : Sundman.ordinary (realize P₀.X) := by
    rw [← Enclosures.fromTrio_ok]
    exact P₀.ordinary h₀
  refine ⟨by simpa only [origin,Rat.cast_zero] using H.flight.origin,?_,?_⟩
  · simpa only [origin,Rat.cast_zero,H.position] using ho
  simp only [Holds,origin,Rat.cast_zero,H.position,H.velocity.deriv,sub_self,norm_zero,le_refl,and_self]

def evaluate (P : Problem) (gs : List Panel) : Option Box := walk (laws P) (origin P) gs

theorem evaluation (H : P₀.Flight h₀ D F) (he : evaluate P₀ gs = some B₁) :
    At B₁ D F := walk_ok (laws_match _) H (at_origin H) he

theorem range_ok (H : P₀.Flight h₀ D F) (he : evaluate P₀ gs = some B₁)
    (hne : gs ≠ []) (hg : ∀ g ∈ gs, γ ≤ g.gap)
    (ht : t ∈ uIcc (0:ℝ) (B₁.time:ℝ)) : t ∈ D ∧ Apart (F t) γ := by
  have ha := at_origin H
  have hl := laws_match h₀
  have hi : Apart (F (origin P₀).time) γ := by
    cases gs with
    | nil => contradiction
    | cons g gs =>
      have hc := (walk_cons (show walk (laws P₀) (origin P₀) (g::gs) = some B₁ from he)).1
      have hh := covers_flight hc hl H (ha.auxiliary H) (left_mem_Icc.mpr zero_le_one)
      simp only [mul_zero,add_zero] at hh
      exact hh.2.1.weaken (by exact_mod_cast hg g List.mem_cons_self)
  apply walk_floor hl H ha he hi (fun g h => by exact_mod_cast hg g h)
  simpa only [origin,Rat.cast_zero] using ht

end Newton

end ThreeBody.Space
