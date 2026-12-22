import ContactCodeSound

/-! Exact dot products of polynomial lists, verified at a large integer. -/
namespace Three.ContactCode
noncomputable section
open Polynomial
variable {E : Type*} [CommRing E] {x u v : E} {B z y : ℤ} {n m : ℕ}


abbrev Row := Coeff × (ℕ → Coeff)

def column (x : E) (j : ℕ) : List Row → E
  | [] => 0
  | r::l => evalAt x r.1*evalAt x (r.2 j)+column x j l

def value (B : ℤ) (j : ℕ) : List Row → ℤ
  | [] => 0
  | r::l => digits B (r.2 j)*digits B r.1+value B j l

def size (j : ℕ) : List Row → ℕ
  | [] => 0
  | r::l => bound (r.2 j)*bound r.1+size j l

theorem column_pack (x : E) (B : ℤ) (j : ℕ) (rs : List Row) :
    Pack x B (column x j rs) (value B j rs) (size j rs) := by
  induction rs with
  | nil => exact Pack.blank
  | cons r l q =>
    rw [column,mul_comm]
    exact ((packed x B (r.2 j)).prod (packed x B r.1)).plus q

def accepted (B : ℤ) (rs : List Row) (j : ℕ) :=
  decide (value B j rs=0) && decide (size j rs<B.natAbs)

theorem col_zero {rs : List Row} {j : ℕ} (x : E) (v : accepted B rs j=true) :
    column x j rs=0 := by
  obtain ⟨e,h⟩ := Bool.and_eq_true _ _ |>.mp v
  have p := column_pack x B j rs
  rw [of_decide_eq_true e] at p
  exact p.sound (of_decide_eq_true h)

end
end Three.ContactCode
