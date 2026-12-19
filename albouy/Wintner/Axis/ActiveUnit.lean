module

public import Axis.Inside

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}


def reduced (v : Valuation E Γ) (ξ y f a c d : E) :=
  d/(ξ*branch v (square (a*f*ξ^2) (c/a*y)))
def poleWeight (v : Valuation E Γ) (ξ y f a c d w : E) :=
  w*f/reduced v ξ y f a c d

structure Input (v : Valuation E Γ) (B : Subfield E) (ξ y x f a c d w : E) : Prop where
  h : Zone v B
  r : 0<v ξ
  t : v (ξ^2)<1
  s : v y<1
  hf : f∈B
  ha : a∈B
  hc : c∈B
  hw : w∈B
  fn : f^2=1
  an : a≠0
  dn : d≠0
  wn : w≠0
  repr : x=f+(a+c*y)*ξ^2
  eq : d^2=1-x^2

namespace Input
variable {f a c d w ξ : E}
variable (k : Input v B ξ y x f a c d w)
include k

theorem fnz : f≠0 := fun h => by simpa [h] using k.fn
theorem fixedT : a*f∈B := B.mul_mem k.ha k.hf
theorem fixedY : c/a∈B := B.div_mem k.hc k.ha
theorem littleT : v (a*f*ξ^2)<1 := mulLittle (k.h.le k.fixedT) k.t
theorem littleY : v (c/a*y)<1 := mulLittle (k.h.le k.fixedY) k.s

theorem lengths :
    x=f*(1+a*f*ξ^2*(1+c/a*y)) := by
  rw [k.repr]
  field_simp [k.an]
  linear_combination -ξ^2*(a+c*y)*k.fn

variable [CharZero E]
theorem radicand :
    d^2 = (-2*(a*f))*ξ^2*square (a*f*ξ^2) (c/a*y) := by
  rw [k.eq,k.lengths,mul_pow,k.fn]
  unfold square;ring

variable [IsAlgClosed E]
theorem branch_sq :
    branch v (square (a*f*ξ^2) (c/a*y))^2 = square (a*f*ξ^2) (c/a*y) :=
  (choose_branch ((square_error k.h k.littleT k.littleY).trans_lt
    (max_lt k.littleT k.littleY))).1

theorem bn : branch v (square (a*f*ξ^2) (c/a*y))≠0 := by
  have e := k.radicand
  rw [←k.branch_sq] at e
  intro bad
  exact pow_ne_zero 2 k.dn (e.trans (by rw [bad,zero_pow (by decide : 2≠0),mul_zero]))

theorem normalized : (reduced v ξ y f a c d)^2= -2*(a*f) := by
  unfold reduced
  rw [div_pow,div_eq_iff (pow_ne_zero _ (mul_ne_zero (v.pos_iff.mp k.r) k.bn)),
    k.radicand,mul_pow,k.branch_sq,mul_assoc]

theorem constant : reduced v ξ y f a c d ∈ B := by
  apply k.h.square_mem
  rw [k.normalized]
  exact B.mul_mem (B.neg_mem (ofNat_mem B 2)) k.fixedT

theorem rn : reduced v ξ y f a c d≠0 :=
  div_ne_zero k.dn (mul_ne_zero (v.pos_iff.mp k.r) k.bn)
theorem weight : poleWeight v ξ y f a c d w∈B :=
  B.div_mem (B.mul_mem k.hw k.hf) k.constant
theorem weight_nz : poleWeight v ξ y f a c d w≠0 :=
  div_ne_zero (mul_ne_zero k.wn k.fnz) k.rn
end Input
end Axis
