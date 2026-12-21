module

public import LineBridge.Reduce
public import LineGuard.Direction

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Strait Beam


/-- One ordered velocity line with two independent slope directions.
Normalizing the first gap fixes its scale but imposes no gap ratio. -/
structure Axes where
  mass : Label → ℝ
  u : ℝ
  v : ℝ
  δ : ℝ
  t : ℝ
  d : ℝ
  e : ℝ
  rate : ℝ
  left : 2<u
  right : u<v
  free : δ*e-t*d≠0

namespace Axes
variable (A : Axes)
def X := LineGuard.sites A.u A.v
def T := EqualStep.shape A.δ A.t
def Z := EqualStep.shape A.d A.e
def det := A.δ*A.e-A.t*A.d
def lead (y : Label → ℝ) := (y 1-y 0)/2
def rest (u : ℝ) (i : Label) (y : Label → ℝ) := y i-y 0-u*lead y

def column (y : Label→ℝ) : Row ℝ :=
  triple (lead y) ((A.e*rest A.u 2 y-A.d*rest A.v 3 y)/A.det)
    ((A.δ*rest A.v 3 y-A.t*rest A.u 2 y)/A.det)

def view (a : Slot) : (Label→ℝ) →ₗ[ℝ] ℝ where
  toFun x := A.column x a
  map_add' x y := by
    cases a <;> simp only [column,triple,lead,rest,Pi.add_apply] <;> ring
  map_smul' c x := by
    cases a <;> simp only [column,triple,lead,rest,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul] <;> ring

lemma linearity (y x : Label→ℝ) (a : ℝ) :
    A.column (a • y+x)=a • A.column y+A.column x := by
  funext i
  exact (map_add (A.view i) _ _).trans (congrArg (·+A.view i x) (map_smul (A.view i) a y))

lemma zero : A.column 0=0 := by funext i;exact map_zero (A.view i)

lemma common (a : ℝ) : A.column (fun _ => a)=0 := by
  funext i
  cases i <;> simp [column,triple,rest,lead]

lemma X_col : A.column A.X=triple 1 0 0 := by
  funext i
  cases i <;> norm_num [column,triple,rest,lead,X,LineGuard.sites]

lemma T_col : A.column A.T=triple 0 1 0 := by
  have p : A.det≠0:=A.free
  funext i
  cases i <;> simp only [column,triple,T,EqualStep.shape,rest,lead,Matrix.cons_val] <;>
    field_simp <;> (try unfold det) <;> ring

lemma Z_col : A.column A.Z=triple 0 0 1 := by
  have p : A.det≠0:=A.free
  funext i
  cases i <;> simp only [column,triple,Z,EqualStep.shape,rest,lead,Matrix.cons_val] <;>
    field_simp <;> (try unfold det) <;> ring

lemma separate : StrictMono A.X := by
  have p:=A.left
  have q:=A.right
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num [X,LineGuard.sites] <;> linarith
end Axes

end LineBasis
