module

public import ThreeBody.SpaceSharedPoint

/-! # Every evaluation reads an existing row array through rational Horner steps -/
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

lemma point_zero : (default : Point).real = 0 := by
  apply encode_injective
  funext i
  rw [encode_apply,Point.sample_eq,map_zero,Pi.zero_apply]
  change (((output (input (fun _ => (0:ℚ))) i : ℚ):ℝ):ℂ) = 0
  rw [Circuit.output_input,Rat.cast_zero,Complex.ofReal_zero]

noncomputable def values (w : Array Point) : Array Sphere := w.map Point.real

def getPoint (w : Array Point) (k : ℕ) := w[k]?.getD default

lemma real_get (w : Array Point) (k : ℕ) : (getPoint w k).real = row (values w) k := by
  simp only [getPoint,row,values,Array.getElem?_map,←point_zero,Option.getD_map]

def evalRat (w : Array Point) (u : ℚ) : Point :=
  ⟨horner rational (fun k => (getPoint w k).data) u (w.size-1) 0⟩

lemma evalRat_eq (hw : 0 < w.size) (u : ℚ) :
    (evalRat w u).real = evaluate (values w) (u:ℝ) := by
  have hr (k : ℕ) : RelRow Exact (getPoint w k).data (row (values w) k) :=
    (real_get w k) ▸ (getPoint w k).rep
  have h := horner_spec rational_models (p := fun k => (getPoint w k).data)
    (u := row (values w)) (rational_models.literal u) (w.size-1) 0
    (fun k _ => hr (0+k))
  rw [Nat.sub_add_cancel hw] at h
  apply Point.exact
  rw [evaluate,partialState,show (values w).size = w.size from Array.size_map]
  simp only [Nat.zero_add] at h
  exact h

def turnRat (back : Bool) : ℚ := if back then -(1/2:ℚ) else 1/2

lemma turnRat_eq (back : Bool) : (turnRat back:ℝ) = Steps.turn back := by
  cases back <;> norm_num [turnRat,Steps.turn]

def update (P : Plan) (back : Bool) (w : Array Point) : Point :=
  (evalRat w (turnRat back)).rounded (terms P+2)

lemma update_ok (P : Plan) (back : Bool) (hw : 0 < w.size) :
    ‖evaluate (values w) (Steps.turn back) - (update P back w).real‖ ≤ noise P/2 := by
  rw [←turnRat_eq,←evalRat_eq hw]
  refine ((evalRat w (turnRat back)).rounded_error _).trans_eq ?_
  rw [noise,pow_add]
  ring

/-- No new coefficient generation is involved in either use of the array. -/
def program (P : Plan) (seed : Point) (supply : Point → Array Point) : Driver Point where
  start _ := seed
  series _ _ := supply
  jump back _ := update P back
  observe _ _ w k := evalRat w (left P.nodes k)

end Shared
end Horizon

end ThreeBody.Space
