module

public import ThreeBody.SpaceNewtonPairs

/-! # Clearing the denominators in the three Newton acceleration equations -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

open Local
variable {p q : Coeff} {b c : ℤ}

variable {U Vₚ W : Vec} {l l₁ l₂ : Lines} {R : ℕ}

/-- The products of G and each corresponding mass. -/
structure Law where
  a : ℚ
  b : ℚ
  c : ℚ
  deriving Repr, DecidableEq

def Law.Matches (L : Law) (M : Masses) : Prop :=
  (L.a:ℝ) = M.G * M.m₁ ∧ (L.b:ℝ) = M.G * M.m₂ ∧ (L.c:ℝ) = M.G * M.m₃

def Law.total (L : Law) := L.a + L.b + L.c

def Law.timeScale (L : Law) (r : ℚ) : Law := ⟨r^2 * L.a,r^2 * L.b,r^2 * L.c⟩

structure Whole where
  a : ℤ
  b : ℤ
  c : ℤ
  den : ℕ
  deriving Repr, DecidableEq

def clear (L : Law) : Whole :=
  ⟨L.a.num * L.b.den * L.c.den,L.b.num * L.a.den * L.c.den,
    L.c.num * L.a.den * L.b.den,L.a.den * L.b.den * L.c.den⟩

def Whole.Matches (J : Whole) (M : Masses) (h : ℝ) : Prop :=
  0 < J.den ∧ (J.a:ℝ) = J.den * (h^2 * (M.G * M.m₁)) ∧
  (J.b:ℝ) = J.den * (h^2 * (M.G * M.m₂)) ∧
  (J.c:ℝ) = J.den * (h^2 * (M.G * M.m₃))

variable {L : Law} {J : Whole} {r : ℚ}

lemma Law.Matches.sum (hh : L.Matches M) : (L.total:ℝ) = M.G * M.total := by
  rw [Law.total,Rat.cast_add,Rat.cast_add,hh.1,hh.2.1,hh.2.2,Masses.total]
  ring

lemma clear_positive (L : Law) : 0 < (clear L).den :=
  Nat.mul_pos (Nat.mul_pos L.a.den_pos L.b.den_pos) L.c.den_pos

lemma num_den (q : ℚ) : (q.num:ℝ) = q.den * (q:ℝ) := by
  rw [Rat.cast_def]
  have : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  field_simp

lemma clear_eq (L : Law) :
    ((clear L).a:ℝ) = (clear L).den * (L.a:ℝ) ∧
    ((clear L).b:ℝ) = (clear L).den * (L.b:ℝ) ∧
    ((clear L).c:ℝ) = (clear L).den * (L.c:ℝ) := by
  simp only [clear,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,num_den]
  constructor
  · ring
  constructor <;> ring

theorem Law.Matches.weights (hh : L.Matches M) (r : ℚ) :
    (clear (L.timeScale r)).Matches M r := by
  refine ⟨clear_positive _,?_⟩
  simpa only [Law.timeScale,Rat.cast_mul,Rat.cast_pow,hh.1,hh.2.1,hh.2.2] using
    clear_eq (L.timeScale r)

def weighted (J : Whole) (l : Lines) : Lines :=
  (addV (intV J.b l.1) (intV J.c l.2.2),
   subV (intV J.c l.2.1) (intV J.a l.1),
   subV (intV (-J.a) l.2.2) (intV J.b l.2.1))

lemma weighted_ok (hj : J.Matches M h) (l : Lines) (x : ℝ) :
    lines (weighted J l) x = ((J.den:ℝ) * h^2) • gravity M (lines l x) := by
  simp only [lines,weighted,intV_eq,addV_eq,subV_eq,Int.cast_neg,hj.2.1,hj.2.2.1,hj.2.2.2,
    gravity]
  apply Prod.ext
  · simp only [Prod.smul_fst]
    module
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd] <;> module

end Newton

end ThreeBody.Space
