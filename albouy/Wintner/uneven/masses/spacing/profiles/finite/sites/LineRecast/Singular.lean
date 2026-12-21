module

public import LineRecast.Residues
public import LineGuard.Finite

@[expose] public section
namespace LineRecast
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon


open LineGuard (F)

/-- Values and derivatives in the direction parameter. -/
structure Tangent where
  val : F
  slope : F

namespace Tangent
instance : Zero Tangent := ⟨⟨0,0⟩⟩
instance : Add Tangent := ⟨fun a b=>⟨a.val+b.val,a.slope+b.slope⟩⟩
instance : Sub Tangent := ⟨fun a b=>⟨a.val-b.val,a.slope-b.slope⟩⟩
instance : Mul Tangent :=
  ⟨fun a b=>⟨a.val*b.val,a.slope*b.val+a.val*b.slope⟩⟩

def hold (a : F) : Tangent := ⟨a,0⟩
def number (i : ℤ) : Tangent := hold i
def vary (a : F) : Tangent := ⟨a,1⟩
end Tangent

def polar {R : Type} [Sub R] [Mul R] (b c : Start R) (i : ℕ) :=
  b.P*c.raw i 0 .third - c.P*b.raw i 0 .third

def adjust {R : Type} [Field R] (b : Start R) (p : R) (q : ℕ→R) (i : ℕ) :=
  (b.raw i 0 .third+q i*((-(p+p)*b.P-b.K)/q 2))/b.P

def tilt {R : Type} [Field R] (s : Start R) :=
  s.numerator Int.cast/s.pivot Int.cast

def near {R : Type} [Field R] (s b : Start R) (q : ℕ→R) :=
  s.bench 1 (tilt s) 1 1 (adjust b (tilt s) q)

def remote {R : Type} [Field R] (s : Start R) :=
  s.bench 1 (tilt s) 1 s.P (fun i=>s.raw i 0 .third)

/-- Only at a disappearing label is a divided difference needed. -/
def shadow (flip : Bool) (t : F) (n : ℕ) : F :=
  let site:=tip Tangent.number flip (Tangent.vary t)
  (polar (site (Tangent.number 1) 0) (site 0 (Tangent.number 1)) n).slope

def witness (flip : Bool) (t h : F) :=
  near (tip Int.cast flip t h 1) (tip Int.cast flip t 1 0) (shadow flip t)

def rejects (b : Bench F) := small (run Int.cast b false)≠0

def good (flip : Bool) (t h : F) : Prop :=
    (tip Int.cast flip t h 1).pivot Int.cast≠0 ∧
    (tip Int.cast flip t 1 (0:F)).P≠0 ∧
    shadow flip t 2≠0 ∧ rejects (witness flip t h)

def far (t h : F) : Prop :=
    (tip Int.cast false t h 1).pivot Int.cast≠0 ∧
    rejects (remote (tip Int.cast false t h 1))

end

end LineRecast
