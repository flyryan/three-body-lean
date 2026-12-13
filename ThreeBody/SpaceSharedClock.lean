module

public import ThreeBody.SpaceSharedAll

/-! # One scalar polynomial suffices at every intermediate clock probe -/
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

/-- The residual is linear in the final pair of coordinates. -/
def residualPoly (w : Array Point) (target u : ℚ) : ℕ → ℕ → ℚ
  | 0,i => (getPoint w i).residual target
  | n+1,i => u * residualPoly w target u n (i+1) + (getPoint w i).residual target

lemma residualPoly_eq (w : Array Point) (target u : ℚ) (n i : ℕ) :
    residualPoly w target u n i =
      (Point.mk (horner rational (fun k => (getPoint w k).data) u n i)).residual target := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [residualPoly,ih,horner]
    simp only [Point.residual,Ops.addRow,Ops.scaleRow,rational]
    ring

def clockCompare (P : Plan) (target : ℚ) (w : Array Point) (k : ℕ) :=
  let r := residualPoly w target (left P.nodes k) (w.size-1) 0
  decide (r + (1+|target|)*Search.noise P.bits < 0)

lemma clockCompare_eq (P : Plan) (target : ℚ) (w : Array Point) (k : ℕ) :
    clockCompare P target w k = compareRat P target false (evalRat w (left P.nodes k)) := by
  rw [clockCompare,residualPoly_eq]
  rfl

def Reads (P : Plan) (C : Cache Point) : Prop :=
  ∀ back j k, C.node back j k = evalRat (C.page back j).2 (left P.nodes k)

lemma program_reads (P : Plan) (p : Point) (supply : Point → Array Point) (n : ℕ) :
    Reads P ((program P p supply).build n) := fun _ _ _ => rfl

lemma program_only_reads (P : Plan) (p : Point) (supply : Point → Array Point) (n : ℕ)
    (back : Bool) : Reads P (((program P p supply).build n).only back) := fun _ _ _ => rfl

def shortlistClock (P : Plan) (C : Cache Point) (back : Bool) (target : ℚ) :=
  let w := narrow P back (fun j => compareRat P target back (C.page back j).1)
    (fun j i => clockCompare P target (C.page back j).2 (i+1))
  (w.1.map C.ticket,w.2)

theorem shortlistClock_eq (h : Reads P C) (back : Bool) (target : ℚ) :
    shortlistClock P C back target = shortlist P C back (compareRat P target) := by
  simp only [shortlistClock,shortlist,Shared.select,clockCompare_eq,show ∀ b j k, C.node b j k = evalRat (C.page b j).2 (left P.nodes k) from h]

def fastQuery (P : Plan) (C : Cache Point) (target : ℚ) :=
  shortlistClock P C (directionRat target) target

theorem fastQuery_eq (h : Reads P C) (target : ℚ) :
    fastQuery P C target = queryRat P C target :=
  shortlistClock_eq h _ _

end Shared
end Horizon

end ThreeBody.Space
