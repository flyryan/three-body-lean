import ContactCodePack

/-! Recovering the zero polynomial from a single exact integer equality with a bound. -/
namespace Three.ContactCode
noncomputable section
open Polynomial
variable {E : Type*} [CommRing E] {x u v : E} {B z y : ℤ} {n m : ℕ}


theorem Pack.tiny (p : Pack x B u z n) (s : n=0) : u=0 := by
  induction p with
  | atom a =>
    have e : a=0 := by omega
    rw [e,Int.cast_zero]
  | indet => exact (by omega : False).elim
  | plus f g l r => rw [l (by omega),r (by omega),zero_add]
  | prod f g l r =>
    rcases Nat.mul_eq_zero.mp s with b|b
    · rw [l b,zero_mul]
    rw [r b,mul_zero]

lemma digit {a t : ℤ} (e : (0:ℤ)=a+B*t) (h : a.natAbs<B.natAbs) :
    a=0 ∧ t=0 := by
  have b : a= -(B*t) := by omega
  have g := congrArg Int.natAbs b
  rw [Int.natAbs_neg,Int.natAbs_mul] at g
  by_cases n : t=0
  · rw [b,n,mul_zero,neg_zero];exact ⟨rfl,rfl⟩
  have u := Nat.mul_le_mul_left B.natAbs (show 1≤t.natAbs by omega)
  rw [Nat.mul_one] at u
  omega

theorem Pack.sound (p : Pack x B u 0 n) (h : n<B.natAbs) : u=0 := by
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases e : n=0
    · exact p.tiny e
    obtain ⟨a,w,t,l,f,i,j,k⟩ := p.peel
    obtain ⟨rfl,rfl⟩ := digit j (by omega)
    rw [i,ih l (by omega) f (by omega),mul_zero,Int.cast_zero,add_zero]

abbrev Coeff := List ℤ

def evalAt (x : E) : Coeff → E
  | [] => 0
  | a::l => (a : E)+x*evalAt x l

def digits (B : ℤ) : Coeff → ℤ
  | [] => 0
  | a::l => a+B*digits B l

def bound : Coeff → ℕ
  | [] => 0
  | a::l => a.natAbs+2*bound l

lemma packed (x : E) (B : ℤ) (l : Coeff) :
    Pack x B (evalAt x l) (digits B l) (bound l) := by
  induction l with
  | nil => exact Pack.blank
  | cons a l h => exact (Pack.atom a).plus (Pack.indet.prod h)

end
end Three.ContactCode
