module

public import ThreeBody.SpaceSharedClock
public import ThreeBody.SpaceArithCircuitPrice

/-! # Binary reduction and a shared representation of the zero constant -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

open Arithmetic
variable {p q : Point} {w : Array Point} {c : Circuit.Plan} {d₀ : Enclosures.Input}
  {C : Cache Point} {target tol : ℚ}

open Enclosures

def cutBits (n : ℕ) (a : Ball) : Ball := ⟨a.mid >>> n,(a.rad >>> n) + 2⟩

lemma cutBits_eq (n : ℕ) (a : Ball) : cutBits n a = shorten n a := by
  simp only [cutBits,shorten,den,Int.shiftRight_eq_div_pow,Nat.cast_pow,Nat.cast_ofNat]

def binaryOps (n : ℕ) : Ops Ball :=
  let zero := point n 0
  ⟨fun q => if q = 0 then zero else point n q,plus,minus,fun a b => cutBits n (product a b)⟩

lemma binaryOps_eq (n : ℕ) : binaryOps n = fixed n := by
  have h : (fun q => if q = 0 then point n 0 else point n q) = point n := by
    funext q
    split
    · next hq => rw [hq]
    · rfl
  simp only [binaryOps,h,cutBits_eq]
  rfl

@[noinline] def fastTable (c : Circuit.Plan) (d₀ : Input) (m n : ℕ) :=
  let f : Name → Ball := fun v => v n
  Circuit.tableWith c (binaryOps n) (mapParams f d₀.params) (f ∘ d₀.seed) m

lemma fastTable_eq (c : Circuit.Plan) (d₀ : Input) (m n : ℕ) :
    fastTable c d₀ m n = generate c d₀ m n := by
  rw [fastTable,binaryOps_eq]
  rfl

end Shared
end Horizon

end ThreeBody.Space
