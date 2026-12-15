module

public import ThreeBody.SpaceFlyoutWaveTail

/-! # Executable Laurent monomials for complex oscillator modes -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
/-- Powers of A, B, conjugate A, conjugate B, S, K, and the imaginary unit.
Only S has a signed exponent. Distance powers are stored separately. -/
structure Mode where
  a : ℕ := 0
  b : ℕ := 0
  c : ℕ := 0
  d : ℕ := 0
  e : ℤ := 0
  k : ℕ := 0
  i : Bool := false
  deriving Inhabited, BEq, ReflBEq, LawfulBEq, Ord, Repr

structure Term where
  mode : Mode
  coeff : ℚ
  deriving Inhabited, Repr

namespace Mode
noncomputable def sign (i : Bool) : ℂ := if i then Complex.I else 1

noncomputable def val (m : Mode) (x : State) : ℂ :=
  x.A^m.a * x.B^m.b * conj x.A^m.c * conj x.B^m.d *
    (x.S:ℂ)^m.e * (x.K:ℂ)^m.k * sign m.i

def flip (m : Mode) : Mode := ⟨m.c,m.d,m.a,m.b,m.e,m.k,m.i⟩
def combine (m t : Mode) : Mode :=
  ⟨m.a+t.a,m.b+t.b,m.c+t.c,m.d+t.d,m.e+t.e,m.k+t.k,m.i ^^ t.i⟩

lemma signbar (i : Bool) : conj (sign i) = (if i then -1 else 1)*sign i := by
  cases i <;> simp [sign]

lemma signmul (i j : Bool) :
    sign i * sign j = (if i && j then -1 else 1)*sign (i ^^ j) := by
  cases i <;> cases j <;> simp [sign,←sq]

lemma flip_val (m : Mode) (x : State) :
    conj (m.val x) = (if m.i then -1 else 1)*m.flip.val x := by
  simp only [flip,val,map_mul,map_pow,map_zpow₀,
    Complex.conj_ofReal,starRingEnd_self_apply,signbar]
  ring

lemma prod_val (m t : Mode) (hs : 0 < x.S) :
    m.val x * t.val x = (if m.i && t.i then -1 else 1)*(m.combine t).val x := by
  have hn : (x.S:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [val,combine,pow_add,zpow_add₀ hn]
  rw [mul_mul_mul_comm _ (sign m.i) _ (sign t.i),signmul]
  ring

lemma blank (x : State) : ({} : Mode).val x = 1 := by simp [val,sign]

end Mode

namespace Term
noncomputable def val (t : Term) (x : State) := (t.coeff:ℂ)*t.mode.val x
def bar (t : Term) : Term :=
  ⟨t.mode.flip, if t.mode.i then -t.coeff else t.coeff⟩
def times (t u : Term) : Term :=
  ⟨t.mode.combine u.mode, if t.mode.i && u.mode.i then -(t.coeff*u.coeff) else t.coeff*u.coeff⟩
def scale (t : Term) (d : ℚ) : Term := ⟨t.mode,t.coeff*d⟩
def opposite (t : Term) : Term := ⟨t.mode,-t.coeff⟩

lemma bar_val (t : Term) (x : State) : t.bar.val x = conj (t.val x) := by
  rw [bar,val,val,map_mul,Mode.flip_val]
  simp only [map_ratCast]
  split <;> push_cast <;> ring

lemma times_val (t u : Term) (hs : 0 < x.S) :
    (t.times u).val x = t.val x * u.val x := by
  rw [times,val,val,val,mul_mul_mul_comm _ (t.mode.val _),Mode.prod_val _ _ hs]
  dsimp only
  split <;> push_cast <;> ring

lemma opposite_val (t : Term) (x : State) : t.opposite.val x = -t.val x := by simp [opposite,val]
lemma scale_val (t : Term) (d : ℚ) (x : State) : (t.scale d).val x = d*t.val x := by
  simp only [scale,val,Rat.cast_mul]; ring

end Term

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
