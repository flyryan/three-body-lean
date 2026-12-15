module

public import ThreeBody.SpaceFlyoutWaveProposal
public import ThreeBody.SpatialReciprocal
public import ThreeBody.SpatialRadical

/-! # An exact integer rotation at the launch point -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Numerical
open Sparse Enclosures
variable {p k x y t : ℝ} {m n : ℕ} {q : ℚ} {a b : Ball}
/-- Real and imaginary parts of a Gaussian integer. -/
structure Pair where
  h : ℤ
  v : ℤ
  deriving Inhabited, Repr

namespace Pair
def step (a : Pair) : Pair := ⟨2*a.h+a.v,2*a.v-a.h⟩
def pow : ℕ → Pair
  | 0 => ⟨1,0⟩
  | n+1 => (pow n).step
def phase (a b : Pair) (odd : Bool) :=
  if odd then a.h*b.v - a.v*b.h else a.h*b.h + a.v*b.v

noncomputable def val (u : Pair) : ℂ := u.h + u.v*Complex.I

lemma step_val (u : Pair) :
    u.step.val = (2-Complex.I)*u.val := by
  rw [step,val,val]
  dsimp only;push_cast
  linear_combination (u.v:ℂ) * Complex.I_sq

lemma pow_val (i : ℕ) : (pow i).val = (2-Complex.I)^i := by
  induction i with
  | zero => simp [pow,val]
  | succ n ih => rw [pow,step_val,ih,pow_succ']

lemma phase_val (a b : Pair) (odd : Bool) :
    (a.val * conj b.val * Mode.sign odd).re = (a.phase b odd:ℝ) := by
  cases odd <;> simp [val,Mode.sign,phase]
  ring
end Pair

def orientation (m : Mode) := (Pair.pow (m.a+m.b)).phase (Pair.pow (m.c+m.d)) m.i

lemma orientation_eq (v : Mode) :
    ((2-Complex.I)^(v.a+v.b)*conj ((2-Complex.I)^(v.c+v.d))*Mode.sign v.i).re =
      (orientation v:ℝ) := by
  rw [orientation,←Pair.phase_val,Pair.pow_val,Pair.pow_val]

def rotate (m : Mode) : Mode := {a:=m.a+m.c,b:=m.b+m.d,e:=m.e,k:=m.k}
def term (t : Term) : Term := ⟨rotate t.mode,t.coeff*orientation t.mode⟩

noncomputable def left (k : ℝ) := (frequency k-k/2)/√5
noncomputable def right (k : ℝ) := (frequency k+k/2)/√5

lemma launch_left : (origin p k).A = (left k : ℂ)*(2-Complex.I) := by
  rw [origin_A,left,Orbit.seed]
  push_cast; ring

lemma launch_right : (origin p k).B = (right k : ℂ)*(2-Complex.I) := by
  rw [origin_B,right,Orbit.seed]
  push_cast; ring

end Tidal.Shooting.Wave.Numerical

end ThreeBody.Space
