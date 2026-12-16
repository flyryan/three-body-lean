module

public import ThreeBody.SpaceSturmCofactor

/-! # Exact arithmetic on the real zero set. -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

namespace Row
variable {p : Row} {x : ℝ}

def compose (p a b : Row) : Row :=
  let c := product a b
  if c.length<(trim p).length then c else rem c p

/-- Exact reciprocal on the real roots. A zero entry gives zero,
as in real division in Lean. No squarefree hypothesis is used. -/
def reciprocal (p q : Row) : Row :=
  if (trim q).length≤1 then [(tip (trim q))⁻¹]
  else
    let u := awayInverse q (trim p).length p
    compose p q (compose p u u)

lemma root {p : Row} (h : x ∈ zeros p) :
    realize p≠0 ∧ eval x (realize p)=0 := by
  have hp : realize p≠0 := by
    intro he
    simp [zeros,he] at h
  exact ⟨hp,(mem_roots hp).mp (Multiset.mem_toFinset.mp h)⟩

lemma compose_ok (h : x ∈ zeros p) (a b : Row) :
    eval x (realize (compose p a b))=eval x (realize a)*eval x (realize b) := by
  obtain ⟨hp,he⟩ := root h
  dsimp only [compose]
  split
  · rw [product_ok,eval_mul]
  rw [rem_eval he hp,product_ok,eval_mul]

lemma reciprocal_ok (h : x ∈ zeros p) (q : Row) :
    eval x (realize (reciprocal p q))=(eval x (realize q))⁻¹ := by
  unfold reciprocal
  split
  · rename_i hc
    rw [constant,eval_C,Rat.cast_inv,is_constant hc]
  dsimp only
  rw [compose_ok h,compose_ok h]
  by_cases hq : eval x (realize q)=0
  · rw [hq,zero_mul,inv_zero]
  obtain ⟨hp,he⟩ := root h
  rw [away_ok _ _ _ hp le_rfl he hq,←mul_assoc,mul_inv_cancel₀ hq,one_mul]

end Row

/-- Rational expressions modulo a fixed polynomial, interpreted as
functions on its distinct real zeros. -/
structure Residue (p : Row) where
  coeffs : Row

namespace Residue
variable {p : Row}

def lit (c : ℚ) : Residue p := ⟨[c]⟩
def coord : Residue p := ⟨[0,1]⟩

instance (n : ℕ) : OfNat (Residue p) n := ⟨lit (n:ℚ)⟩
instance : Add (Residue p) := ⟨fun a b => ⟨Row.plus a.coeffs b.coeffs⟩⟩
instance : Neg (Residue p) := ⟨fun a => ⟨Row.times (-1) a.coeffs⟩⟩
instance : Sub (Residue p) := ⟨fun a b => ⟨Row.minus a.coeffs b.coeffs⟩⟩
instance : Mul (Residue p) := ⟨fun a b => ⟨Row.compose p a.coeffs b.coeffs⟩⟩
instance : Inv (Residue p) := ⟨fun a => ⟨Row.reciprocal p a.coeffs⟩⟩
instance : Div (Residue p) := ⟨fun a b => a*b⁻¹⟩

def power (a : Residue p) : ℕ → Residue p
  | 0 => 1
  | 1 => a
  | n+2 => power a (n+1)*a

instance : Pow (Residue p) ℕ := ⟨power⟩

noncomputable def read (x : ℝ) (a : Residue p) : ℝ := eval x (Row.realize a.coeffs)

lemma read_lit (x : ℝ) (c : ℚ) : read x (lit c : Residue p)=(c:ℝ) := by
  simp [read,lit,Row.constant]

lemma read_coord (x : ℝ) : read x (coord : Residue p)=x := by simp [read,coord,Row.realize]

lemma read_num (x : ℝ) (n : ℕ) :
    read x (OfNat.ofNat n : Residue p)=((n:ℕ):ℝ) := by
  change read x (lit (n:ℚ) : Residue p)=_
  rw [read_lit,Rat.cast_natCast]

end Residue

end ThreeBody.Space.RootSigns
