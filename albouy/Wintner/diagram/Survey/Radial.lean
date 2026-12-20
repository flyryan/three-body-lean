module

public import Survey.Projection

@[expose] public section
namespace Survey
open Compass Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {α : Type} {m : Label → ℝ} {u : Row Label ℝ} {G : ℝ}
  {i j k l : Label} {A : Input} {D : Table ℝ}

/-- All weights in the force projections are rational multiples of
the six input square roots. -/
def dot (x : Input) (i j : Label) :=
  (x.data i 0+x.data j 0-x.data i j)/2

def weight (x : Input) (i j k : Label) :=
  x.mass k/(x.data k i)^2 * (dot x k j-dot x i j)

def total (B : Ops α) (y : Label → α) :=
  B.add (B.add (y 0) (y 1)) (B.add (y 2) (y 3))

def entry (x : Input) (B : Ops α) (T : Table α) (i j : Label) :=
  total B fun k => B.scale (weight x i j k) (T k i)

def change (x : Input) (B : Ops α) (T : Table α) (i j : Label) :=
  B.sub (entry x B T i j) (entry x B T 0 j)

lemma dot_real (w : edge u=A.squares) (i j : Label) :
    (dot A i j:ℝ)=inner u i j := by
  unfold dot
  push_cast
  change (A.squares i 0+A.squares j 0-A.squares i j)/2=_
  rw [←w]
  simp only [edge,inner,sub_dotProduct,dotProduct_sub,
    dotProduct_comm (u j) (u i),dotProduct_comm (u 0) (u i),
    dotProduct_comm (u 0) (u j)]
  ring

lemma square_real (w : edge u=A.squares) (i j : Label) :
    (A.data i j:ℝ)=len (u i-u j)^2 := by
  change A.squares i j=_
  rw [←w,len_sq,edge]

lemma weight_real (w : edge u=A.squares) (i j k : Label) :
    (weight A i j k:ℝ)*len (u k-u i) =
      (A.masses k*(len (u k-u i))⁻¹^3) * ((u k-u i) ⬝ᵥ (u j-u 0)) := by
  rw [weight,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_sub,dot_real w,dot_real w,
    square_real w]
  have p : inner u k j-inner u i j=(u k-u i) ⬝ᵥ (u j-u 0) := by
    rw [inner,inner,←sub_dotProduct,sub_sub_sub_cancel_right]
  rw [p,Input.masses]
  by_cases z : len (u k-u i)=0
  · simp [z]
  field_simp

variable {B : Ops α} {f : α → ℝ} {T : Table α}

lemma total_ok (h : Models B f) (y : Label → α) :
    f (total B y)=∑ k,f (y k) := by
  simp [total,h.add,Four.Label,Fin.sum_univ_succ,add_assoc]

lemma entry_ok (w : edge u=A.squares) (h : Models B f)
    (a : ∀ i j,f (T i j)=len (u i-u j)) (i j : Label) :
    f (entry A B T i j)=force A.masses u i ⬝ᵥ (u j-u 0) := by
  rw [entry,total_ok h,force,sum_dotProduct]
  exact Finset.sum_congr rfl fun k _=>by
    rw [h.scale,a,weight_real w,smul_dotProduct,smul_eq_mul]

lemma change_ok (w : edge u=A.squares) (h : Models B f)
    (a : ∀ i j,f (T i j)=len (u i-u j)) (i j : Label) :
    f (change A B T i j) = relative A.masses u i j := by
  rw [change,h.sub,entry_ok w h a,entry_ok w h a,relative,sub_dotProduct]

end Survey
