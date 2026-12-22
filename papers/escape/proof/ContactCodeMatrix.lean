import ContactCodeColumn

/-! Summation of a checked polynomial identity acting on an arbitrary vector. -/
namespace Three.ContactCode
noncomputable section
open Polynomial
variable {E : Type*} [CommRing E] {x u v : E} {B z y : ℤ} {n m : ℕ}


abbrev Line := ℕ → Coeff

def dot (w : ℕ → E) (v : ℕ → E) : ℕ → E
  | 0 => 0
  | n+1 => dot w v n+w n*v n

def read (x : E) (a : Line) (v : ℕ → E) (n : ℕ) :=
  dot (fun j => evalAt x (a j)) v n

def total (x : E) (v : ℕ → E) (n : ℕ) : List Row → E
  | [] => 0
  | r::l => evalAt x r.1 * read x r.2 v n + total x v n l

lemma swap (x : E) (v : ℕ → E) (n : ℕ) (rs : List Row) :
    total x v n rs=dot (fun j => column x j rs) v n := by
  induction rs with
  | nil =>
    induction n with
    | zero => rfl
    | succ _ ih => rw [dot,column,zero_mul,add_zero,←ih];rfl
  | cons r l h =>
    rw [total,h,read]
    clear h
    induction n with
    | zero => simp only [dot,mul_zero,zero_add]
    | succ n ih =>
      rw [dot,dot,dot,column,←ih]
      ring

theorem zero (x : E) (v : ℕ → E) {rs : List Row}
    (w : ∀ j, j<n → accepted B rs j=true) : total x v n rs=0 := by
  rw [swap]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot,col_zero x (w n (by omega)),zero_mul,add_zero]
    exact ih fun j k => w j (by omega)

def valid (x : E) (v : ℕ → E) (n : ℕ) : List Row → Prop
  | [] => True
  | r::l => read x r.2 v n=0 ∧ valid x v n l

lemma vanish {v : ℕ → E} {rs : List Row} (w : valid x v n rs) :
    total x v n rs=0 := by
  induction rs with
  | nil => rfl
  | cons r l ih =>
    rw [valid] at w
    rw [total,w.1,mul_zero,zero_add]
    exact ih w.2

theorem combine {a : Coeff} {r : Line} {v : ℕ → E} {rs : List Row}
    (c : ∀ j, j<n → accepted B ((a,r)::rs) j=true)
    (w : valid x v n rs) :
    evalAt x a*read x r v n=0 := by
  have e := zero x v c
  rwa [total,vanish w,add_zero] at e

end
end Three.ContactCode
