module

public import ThreeBody.SpaceNewtonMultiply
public import ThreeBody.SpaceNewtonTube

/-! # Three-coordinate integer polynomials for the position certificates -/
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

def mulIndex : ℕ → Coeff → Coeff
  | _,[] => [0]
  | i,a::q => ((i:ℤ)*a) :: mulIndex (i+1) q

def diffZ : Coeff → Coeff
  | [] => []
  | _::p => mulIndex 1 p

lemma mulIndex_shift (p : Coeff) (i : ℕ) :
    plus p (mulIndex i p) = mulIndex (i+1) p := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih =>
    rw [mulIndex,mulIndex,plus,ih]
    congr 1
    push_cast
    ring

lemma diff_eq (p : Coeff) : diffZ p = derivative p := by
  cases p with
  | nil => rfl
  | cons x p =>
    rw [diffZ]
    induction p generalizing x with
    | nil => rfl
    | cons a p ih =>
      rw [derivative,←ih a,plus,mulIndex,mulIndex_shift]
      simp

abbrev Vec := Coeff × Coeff × Coeff
abbrev Lines := Bodies Vec

def transform (f : Coeff → Coeff) (v : Vec) : Vec := (f v.1,f v.2.1,f v.2.2)

def combineV (f : Coeff → Coeff → Coeff) (v w : Vec) : Vec :=
  (f v.1 w.1,f v.2.1 w.2.1,f v.2.2 w.2.2)

def addV := combineV plus
def subV := combineV minus
def intV (k : ℤ) := transform (times k)
def mulV (w : Coeff) := transform (mulZ w)
def diffV := transform diffZ

noncomputable def raw (v : Vec) (x : ℝ) : Fin 3 → ℝ :=
  ![ev v.1 x,ev v.2.1 x,ev v.2.2 x]

noncomputable def vec (v : Vec) (x : ℝ) : E := WithLp.toLp 2 (raw v x)

lemma vec_0 (v : Vec) (x : ℝ) : vec v x 0 = ev v.1 x := rfl
lemma vec_1 (v : Vec) (x : ℝ) : vec v x 1 = ev v.2.1 x := rfl
lemma vec_2 (v : Vec) (x : ℝ) : vec v x 2 = ev v.2.2 x := rfl

lemma addV_eq (v w : Vec) (x : ℝ) : vec (addV v w) x = vec v x + vec w x := by
  ext i
  fin_cases i <;> simp [addV,combineV,vec,raw,plus_ev]

lemma subV_eq (v w : Vec) (x : ℝ) : vec (subV v w) x = vec v x - vec w x := by
  ext i
  fin_cases i <;> simp [subV,combineV,vec,raw,minus_ev]

lemma intV_eq (k : ℤ) (v : Vec) (x : ℝ) : vec (intV k v) x = (k:ℝ) • vec v x := by
  ext i
  fin_cases i <;> simp [intV,transform,vec,raw,times_ev]

lemma mulV_eq (w : Coeff) (v : Vec) (x : ℝ) : vec (mulV w v) x = ev w x • vec v x := by
  ext i
  fin_cases i <;> simp [mulV,transform,vec,raw,mulZ_ev]

lemma vec_deriv (v : Vec) (x : ℝ) : HasDerivAt (vec v) (vec (diffV v) x) x := by
  have hr : HasDerivAt (raw v) (raw (diffV v) x) x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [raw,diffV,transform,diff_eq] <;> apply ev_deriv
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt x hr

end Newton

end ThreeBody.Space
