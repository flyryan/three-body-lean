module

public import Axis.ActiveUnit

@[expose] public section
noncomputable section
namespace Axis.Input
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {ξ y x f a c d w : E}
variable [IsAlgClosed E] (k : Input v B ξ y x f a c d w)
include k

theorem val [CharZero E] :
    poleWeight v ξ y f a c d w * valA v (a*f*ξ^2) (c/a*y) =
    ξ*(w*x/d) := by
  unfold poleWeight reduced valA cube
  have h := k.branch_sq
  have n := k.bn
  generalize branch v (square (a*f*ξ^2) (c/a*y)) = r at h n ⊢
  rw [k.lengths,←h]
  field_simp [k.dn,n,v.pos_iff.mp k.r]

theorem grad [CharZero E] :
    (poleWeight v ξ y f a c d w*(c/a))*gradA v (a*f*ξ^2) (c/a*y) =
    ξ^3*(w*c/d^3) := by
  have h := k.radicand
  rw [←k.branch_sq] at h
  unfold poleWeight reduced gradA cube
  rw [show d^3=d*d^2 by ring,h]
  field_simp [k.dn,k.bn,v.pos_iff.mp k.r,k.an,k.fnz]
  ring_nf
  rw [k.fn,mul_one]
end Axis.Input
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {a z d w c : E}

def carried (v : Valuation E Γ) (a z d w : E) := w/(d/res v a z)^3

namespace Regular
variable [IsAlgClosed E] (k : Regular B a)
include k

theorem base_mem (h : Zone v B) (n : v (z-a)<1) (eq : d^2=1-z^2) :
    d/res v a z ∈ B := by
  apply h.square_mem
  by_cases ne : res v a z=0
  · simp [ne]
  rw [div_pow,eq,← k.square h n,mul_div_cancel_right₀ _ (pow_ne_zero _ ne)]
  exact B.sub_mem B.one_mem (B.pow_mem k.mem _)

theorem weight (h : Zone v B) (n : v (z-a)<1) (eq : d^2=1-z^2) (hw : w∈B) :
    carried v a z d w ∈ B := B.div_mem hw (B.pow_mem (k.base_mem h n eq) 3)

variable [CharZero E]

theorem base_ne_zero (h : Zone v B) (n : v (z-a)<1) : res v a z ≠ 0 :=
  v.pos_iff.mp (by rw [k.unit h n];exact zero_lt_one)

theorem weight_ne (h : Zone v B) (n : v (z-a)<1) (nd : d≠0) (wn : w≠0) :
    carried v a z d w ≠0 := div_ne_zero wn (pow_ne_zero _ (div_ne_zero nd (k.base_ne_zero h n)))

theorem grad (h : Zone v B) (n : v (z-a)<1) (nd : d≠0) :
    carried v a z d w*c*dg v a z=w*c/d^3 := by
  unfold carried dg
  have nz := k.base_ne_zero h n
  generalize res v a z = l at nz ⊢
  field_simp [nd,nz]

theorem val (h : Zone v B) (n : v (z-a)<1) (eq : d^2=1-z^2) (nd : d≠0) :
    carried v a z d w*reg v a z=w*z/d := by
  unfold reg
  rw [←mul_assoc,k.grad h n nd,←eq]
  field_simp [nd]

end Regular
end Axis
