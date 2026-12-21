module

public import LineLanes.Nulls

@[expose] public section
namespace LineLanes
open Data



/-- Multiplication of a dual-number monomial at the two test points. -/
def uFactor (j : ℕ) : ℤ := if iy j + iz j = 0 then 1 else 0
def vFactor (j : ℕ) : ℤ := if iy j + iz j = 0 then (-5:ℤ)^ix j else 0
def tFactor (j : ℕ) : ℤ :=
  if iy j ≠ 0 then 0
  else if iz j = 0 then -666 * ix j * (-5:ℤ)^ix j
  else if iz j = 1 then -1665 * (-5:ℤ)^ix j
  else 0

lemma Fits.u {i j : ℕ} (h : Fits i j) : phi (i+j) = uFactor j * phi i := by
  unfold phi uFactor
  rw [h.y,h.z,h.same]
  by_cases a : iy i + iz i=0 <;> by_cases b : iy j + iz j=0 <;>
    simp only [a,b,show iy i+iy j+(iz i+iz j)=0 ↔ iy i+iz i=0 ∧ iy j+iz j=0 by omega] <;> simp

lemma Fits.v {i j : ℕ} (h : Fits i j) : psi (i+j) = vFactor j * psi i := by
  unfold psi vFactor vbase
  rw [h.x,h.y,h.z,h.same,pow_add]
  by_cases a : iy i + iz i=0 <;> by_cases b : iy j + iz j=0 <;>
    simp only [a,b,show iy i+iy j+(iz i+iz j)=0 ↔ iy i+iz i=0 ∧ iy j+iz j=0 by omega] <;> simp [mul_left_comm, mul_assoc, mul_comm]

lemma Fits.t {i j : ℕ} (h : Fits i j) :
    chi (i+j) = vFactor j * chi i + tFactor j * psi i := by
  have b : vbase (i+j) = vbase i := by unfold vbase; rw [h.same]
  unfold chi vFactor tFactor psi
  rw [h.x,h.y,h.z,b,h.same,pow_add,Nat.cast_add]
  by_cases yi : iy i=0
  · by_cases yj : iy j=0
    · simp only [yi,yj,zero_add,ne_eq,not_true_eq_false,ite_false]
      by_cases zi : iz i=0
      · simp only [zi,zero_add,ite_true]
        split_ifs <;> ring1
      by_cases zj : iz j=0
      · simp only [zj,add_zero,ite_true,zi,ite_false]
        split_ifs <;> ring1
      have q : iz i+iz j≠1 := by omega
      simp [zi,zj,q]
    · simp [yi,yj]
  · simp [yi]

end LineLanes
