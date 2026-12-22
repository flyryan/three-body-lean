import PlaneRankFinal

/-! An elementary exact test for univariate integer polynomial identities. -/
namespace Three.ContactCode
noncomputable section
open Polynomial
variable {E : Type*} [CommRing E] {x u v : E} {B z y : ℤ} {n m : ℕ}


/-- A polynomial expression at x, its value at an integer B, and a
bound on the coefficient mass with weight two per power. -/
inductive Pack (x : E) (B : ℤ) : E → ℤ → ℕ → Prop
  | atom (a : ℤ) : Pack x B (a:E) a a.natAbs
  | indet : Pack x B x B 2
  | plus {u : E} {z : ℤ} {n : ℕ} {v : E} {y : ℤ} {m : ℕ} : Pack x B u z n → Pack x B v y m → Pack x B (u+v) (z+y) (n+m)
  | prod {u : E} {z : ℤ} {n : ℕ} {v : E} {y : ℤ} {m : ℕ} : Pack x B u z n → Pack x B v y m → Pack x B (u*v) (z*y) (n*m)

lemma Pack.blank : Pack x B 0 0 0 := by
  simpa using (Pack.atom (x:=x) (B:=B) 0)

lemma mass {a b : ℤ} {r s : ℕ}
    (i : a.natAbs+2*r≤n) (j : b.natAbs+2*s≤m) :
    (a*b).natAbs+2*(r*m+a.natAbs*s)≤n*m := by
  rw [Int.natAbs_mul]
  calc
    _ = a.natAbs*(b.natAbs+2*s)+2*r*m := by ring
    _ ≤ a.natAbs*m+2*r*m := Nat.add_le_add_right (Nat.mul_le_mul_left _ j) _
    _ = (a.natAbs+2*r)*m := by ring
    _ ≤ n*m := Nat.mul_le_mul_right _ i

theorem Pack.peel (p : Pack x B u z n) :
    ∃ (a : ℤ) (w : E) (t : ℤ) (l : ℕ), Pack x B w t l ∧
      u=a+x*w ∧ z=a+B*t ∧ a.natAbs+2*l≤n := by
  induction p with
  | atom a =>
    refine ⟨a,0,0,0,blank,?_,?_,?_⟩ <;> simp
  | indet =>
    refine ⟨0,1,1,1,?_,?_,?_,?_⟩
    · simpa using (Pack.atom (x:=x) (B:=B) 1)
    all_goals simp
  | plus f g l r =>
    obtain ⟨a,w,t,j,h,i,k,b⟩ := l
    obtain ⟨a',w',t',j',h',i',k',b'⟩ := r
    refine ⟨a+a',_,_,_,h.plus h',?_,?_,?_⟩
    · rw [i,i',Int.cast_add];ring
    · rw [k,k'];ring
    have := Int.natAbs_add_le a a'
    omega
  | @prod u z n v y m f g l r =>
    obtain ⟨a,w,t,j,h,i,k,b⟩ := l
    obtain ⟨a',w',t',j',h',i',k',b'⟩ := r
    refine ⟨a*a',_,_,_,(h.prod g).plus ((Pack.atom a).prod h'),?_,?_,mass b b'⟩
    · rw [i,i',Int.cast_mul];ring
    · rw [k,k'];ring

end
end Three.ContactCode
