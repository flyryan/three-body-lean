import ExitSeriesFinal

/-! Four elementary readings for each of the three free radii. -/
namespace Three.ExitAlphabet
noncomputable section
open MvPolynomial ExitRate ExitLift ExitSeries LineValue ExitPulse
variable {E K : Type} [Field E] [Field K] {s : E} {D W : E → E} {k : ℝ →+* E}
  {P : LineValue.Point K E} {r : Edge → E} {a b ε : Edge → ℝ}


abbrev Slot := Edge × Fin 4
abbrev Expr := MvPolynomial Slot ℝ

/-- Inverse radius, shifted ratio subtracted from one, inverse cube, shifted inverse cube. -/
def input (k : ℝ →+* E) (s : E) (r : Edge → E) (a : Edge → ℝ) : Slot → E
  | (j,0) => (r j)⁻¹
  | (j,1) => 1-(s+k (a j))/r j
  | (j,2) => (r j)⁻¹^3
  | (j,3) => (s+k (a j))*(r j)⁻¹^3

def lead (ε : Edge → ℝ) (j : Slot) := if j.2=1 then 1-ε j.1 else 0

def nextAt (ε : Edge → ℝ) (j : Slot) := if j.2=0 then ε j.1 else 0

def run (k : ℝ →+* E) (s : E) (r : Edge → E) (a : Edge → ℝ) : Expr →+* E :=
  eval₂Hom k (input k s r a)

def start (ε : Edge → ℝ) : Expr →+* ℝ := eval (lead ε)

local instance edges : Fintype Edge := ⟨{.x,.y,.z},by intro e;cases e <;> simp⟩

def pulse (ε : Edge → ℝ) : Expr → ℝ := ExitPrimitive.slope (start ε) (nextAt ε)

lemma rule (ε : Edge → ℝ) : Rule (start ε) (pulse ε) :=
  ExitPrimitive.rule _ _

lemma pulse_X (ε : Edge → ℝ) (i : Slot) : pulse ε (X i)=nextAt ε i :=
  ExitPrimitive.slot _ _

lemma pulse_C (ε : Edge → ℝ) (c : ℝ) : pulse ε (C c)=0 := by
  simp [pulse,ExitPrimitive.slope]

lemma start_X (ε : Edge → ℝ) (i : Slot) : start ε (X i)=lead ε i :=
  eval_X _

lemma start_C (ε : Edge → ℝ) (c : ℝ) : start ε (C c)=c :=
  eval_C _

lemma run_X (k : ℝ →+* E) (s : E) (r : Edge → E) (a : Edge → ℝ) (i : Slot) :
    run k s r a (X i)=input k s r a i := eval₂Hom_X' _ _ _

lemma run_C (k : ℝ →+* E) (s : E) (r : Edge → E) (a : Edge → ℝ) (c : ℝ) :
    run k s r a (C c)=k c := eval₂Hom_C _ _ _

end
end Three.ExitAlphabet
