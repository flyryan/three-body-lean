module

public import Strait.Moment
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace LineMoment

/-! Solve for the three consecutive weighted differences using the common
sum of opposite edges. Units are chosen so the first gap is one. -/
variable (u v : ℝ)

/-- Fourth powers arise from two squared denominators. -/
def L : ℝ := (1+u)^4
def R : ℝ := (u+v)^4
def K : ℝ := (1+u+v)^4

def A := L u*(R u v-v^4)*(K u v+u^4) - u^4*(L u+R u v)*(K u v-v^4)
def B := L u*(R u v-v^4)*(K u v-1) - R u v*(L u-1)*(K u v-v^4)
def C := u^4*(L u+R u v)*(K u v-1) - R u v*(L u-1)*(K u v+u^4)
def D := (R u v-v^4)*K u v*(1+u^4) - u^4*(1+R u v)*(K u v-v^4)
def E := A u v+C u v-D u v
def F := A u v+C u v-B u v

def P := -(1+u)*C u v-v*D u v
def Q := (u+v)*C u v-v*E u v
def S := -u*C u v-v*B u v
def T := (1+u+v)*C u v-v*F u v

def pivot := (u+v)*u*P u v*T u v - (1+u)*(1+u+v)*Q u v*S u v

theorem across : L u*D u v=A u v + u^4*B u v := by
  unfold D A B
  ring

end LineMoment
