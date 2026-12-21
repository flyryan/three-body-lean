module

public import LineSpan.Coverage
public import LineJet.Tests

@[expose] public section
noncomputable section
namespace LineSpan
open scoped Matrix Classical
open LineJet LineJet.Expr

/-- Values on the two slope monomials, in the three label directions.
The third coordinate of the squared first slope is normalized to -1. -/
def table (g : ℕ) : Row Expr :=
  match g with
  | 1 => triple (-atom 13) 0 0
  | 2 => triple (atom 43) (-atom 17) 0
  | 4 => triple (atom 23) (atom 29) (-1)
  | 8 => triple (atom 53) (atom 59) (atom 37)
  | 16 => triple (atom 61) (atom 67) (atom 41)
  | 32 => triple (atom 71) (atom 73) (atom 47)
  | 64 => triple (atom 79) (atom 83) (atom 127)
  | 3 => triple (atom 89) (atom 97) (-atom 19)
  | 6 => triple (atom 101) (atom 103) (atom 31)
  | 12 => triple (atom 107) (atom 109) (atom 113)
  | 24 => triple (atom 131) (atom 137) (atom 139)
  | 48 => triple (atom 149) (atom 151) (atom 157)
  | 9 => triple (atom 163) (atom 167) (atom 173)
  | 18 => triple (atom 179) (atom 181) (atom 191)
  | 36 => triple (atom 193) (atom 197) (atom 199)
  | 27 => triple (atom 211) (atom 223) (atom 227)
  | _ => triple 0 0 0

def studyHalf : Plan :=
  ⟨atom 5,atom 7,1,4,atom 11,atom 13,table⟩

def verified (p : Plan) (n : ℕ) (u : Expr) :=
  usable p n && zeroTest (row p n-u)

theorem zeros {E : Env} {p : Plan} {s : Data} {x : Positions} {n : ℕ} {y : Expr}
    (h : Ready E p s) (w : Law s x) (t : verified p n y=true) :
    val (edge E 0 0) y=0 := by
  obtain ⟨a,b⟩:=Bool.and_eq_true _ _ |>.mp t
  rw [←eq_of_test _ _ _ b]
  exact zero_row h w a 0 0

end LineSpan
