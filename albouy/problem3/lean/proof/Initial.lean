import Denom

/-! A nontrivial derivation on a subring induces a nontrivial
derivation on leading forms, even if the degree shift on that
subring is smaller than on the ambient algebra. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K : Type*} [Field K]

lemma top_mul {p q : Poly K} {m n : ℕ} (hp : p.totalDegree≤m) (hq : q.totalDegree≤n) :
    HC (m+n) (p*q) = HC m p * HC n q := by
  have e : HC (m+n) ((∑ i ∈ Finset.range (m+1), HC i p) *
      (∑ j ∈ Finset.range (n+1), HC j q))=HC m p*HC n q := by
    rw [Finset.sum_mul]
    unfold HC
    rw [map_sum,Finset.sum_eq_single m]
    · rw [Finset.mul_sum,map_sum,Finset.sum_eq_single n]
      · exact (hc_hom ((homhc m p).mul (homhc n q)) (m+n)).trans (ite_eq_left rfl)
      · intro j hj jne
        rw [Finset.mem_range] at hj
        exact (hc_hom ((homhc m p).mul (homhc j q)) (m+n)).trans (ite_eq_right (by omega))
      · simp
    · intro i hi ine
      rw [Finset.mem_range] at hi
      rw [Finset.mul_sum,map_sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      exact (hc_hom ((homhc i p).mul (homhc j q)) (m+n)).trans (ite_eq_right (by omega))
    · simp
  rwa [expand _ _ hp,expand _ _ hq] at e

def Shifted (L : Subring (Poly K)) (Z : Poly K → Poly K) (s : ℕ) :=
  ∀ p∈L, (Z p).totalDegree ≤ p.totalDegree+s

variable {L : Subring (Poly K)} {Z : Poly K → Poly K} {s : ℕ}

theorem initial_witness (d : Law Z) (h : ∃ s, Shifted L Z s)
    {J : Poly K} (j : J∈L) (nz : Z J≠0) (le : J.totalDegree ≤ (Z J).totalDegree) :
    ∃ s, Shifted L Z s ∧ ∃ p∈L, p≠0 ∧ HC (p.totalDegree+s) (Z p)≠0 := by
  classical
  let s := Nat.find h
  have b : Shifted L Z s := Nat.find_spec h
  refine ⟨s,b,?_⟩
  by_cases z : s=0
  · refine ⟨J,j,fun e => nz (by rw [e,d.zero]),?_⟩
    rw [show J.totalDegree+s=(Z J).totalDegree by have := b _ j;omega]
    exact top_nz nz
  have fail : ¬Shifted L Z (s-1) := Nat.find_min h (show s-1<s by omega)
  unfold Shifted at fail
  push Not at fail
  obtain ⟨p,hp,big⟩ := fail
  have n : Z p≠0 := by intro e;rw [e,totalDegree_zero] at big;omega
  refine ⟨p,hp,fun e => n (by rw [e,d.zero]),?_⟩
  rw [show p.totalDegree+s=(Z p).totalDegree by have := b _ hp;omega]
  exact top_nz n

/-- One homogeneous value and its derivative, obtained from a polynomial
of bounded degree. At degree n the second component has degree n+s. -/
def Piece (L : Subring (Poly K)) (Z : Poly K → Poly K) (s n : ℕ) (a b : Poly K) :=
  ∃ p∈L, p.totalDegree≤n ∧ HC n p=a ∧ HC (n+s) (Z p)=b

namespace Piece
variable {n m : ℕ} {a b c e : Poly K}

lemma zero (d : Law Z) (n : ℕ) : Piece L Z s n 0 0 :=
  ⟨0,L.zero_mem,by simp,by simp [HC],by simp [HC,d.zero]⟩

lemma unique (d : Law Z) (le : Shifted L Z s) (h : Piece L Z s n 0 b) : b=0 := by
  obtain ⟨p,hp,pn,z,rfl⟩ := h
  by_cases n0 : p=0
  · simp [n0,d.zero,HC]
  exact hc_zero _ (by have := le p hp;have := deg_cut p pn z n0;omega)

lemma add (d : Law Z) (x : Piece L Z s n a b) (y : Piece L Z s n c e) :
    Piece L Z s n (a+c) (b+e) := by
  obtain ⟨p,hp,pn,rfl,rfl⟩ := x
  obtain ⟨q,hq,qn,rfl,rfl⟩ := y
  exact ⟨_,L.add_mem hp hq,(totalDegree_add _ _).trans (max_le pn qn),
    map_add _ _ _,by rw [d.add,HC,map_add]⟩

lemma neg (d : Law Z) (x : Piece L Z s n a b) : Piece L Z s n (-a) (-b) := by
  obtain ⟨p,hp,pn,rfl,rfl⟩ := x
  exact ⟨_,L.neg_mem hp,by simpa using pn,map_neg _ _,by rw [d.neg,HC,map_neg]⟩

lemma mul (d : Law Z) (le : Shifted L Z s)
    (x : Piece L Z s n a b) (y : Piece L Z s m c e) :
    Piece L Z s (n+m) (a*c) (b*c+a*e) := by
  obtain ⟨p,hp,pn,rfl,rfl⟩ := x
  obtain ⟨q,hq,qm,rfl,rfl⟩ := y
  refine ⟨_,L.mul_mem hp hq,(totalDegree_mul _ _).trans (Nat.add_le_add pn qm),
    top_mul pn qm,?_⟩
  rw [prodD d,HC,map_add]
  have p' : (Z p).totalDegree ≤ n+s := (le p hp).trans (Nat.add_le_add_right pn s)
  have q' : (Z q).totalDegree ≤ m+s := (le q hq).trans (Nat.add_le_add_right qm s)
  exact congrArg₂ (·+·) (by rw [show n+m+s=n+s+m by omega];exact top_mul p' qm)
    (by rw [Nat.add_assoc];exact top_mul pn q')

end Piece
#print axioms initial_witness
#print axioms Piece.mul
end
end Three
