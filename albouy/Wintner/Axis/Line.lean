module

public import Axis.Shape

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] {D : Derivation ℤ F F}

variable {m b z : Label→F} {i j k l : Label}


def diff (z : Label → F) (i j : Label) := z i-z j

def proj (b z : Label→F) (i j : Label) := (z i-z j)/(b i-b j)
def incidence (b : Label→F) (i j r : Label) :=
  ((if r=i then 1 else 0) - (if r=j then 1 else 0))/(b i-b j)
namespace incidence
theorem sum (b : Label → F) (i j : Label) : ∑ r, incidence b i j r = 0 := by
  simp only [incidence,div_eq_mul_inv,←Finset.sum_mul,sum_sub_distrib]
  simp

theorem test (b z : Label→F) (i j : Label) :
    ∑ r, incidence b i j r * z r = proj b z i j := by
  simp only [incidence,sub_mul,ite_mul,one_mul,zero_mul,
    div_eq_mul_inv,sum_sub_distrib]
  simp [proj,div_eq_mul_inv];ring

theorem fst (b : Label→F) (p : i≠j) : incidence b i j i = (b i-b j)⁻¹ := by
  simp [incidence,p]
theorem snd (b : Label→F) (p : i≠j) : incidence b i j j = -(b i-b j)⁻¹ := by
  simp [incidence,p.symm,div_eq_mul_inv]
theorem miss (b : Label→F) (p : k≠i) (q : k≠j) : incidence b i j k=0 := by
  simp [incidence,p,q]

theorem support (p : b i≠b j) (r : Label) :
    incidence b i j r ≠0 ↔ r=i ∨ r=j := by
  constructor
  · contrapose
    intro n
    exact miss b (not_or.mp n).1 (not_or.mp n).2
  have e : i≠j := fun a => p (congrArg b a)
  rintro (rfl|rfl)
  · rw [fst b e];exact inv_ne_zero (sub_ne_zero.mpr p)
  rw [snd b e];exact neg_ne_zero.mpr (inv_ne_zero (sub_ne_zero.mpr p))
end incidence

theorem proj_self (p : b i ≠ b j) : proj b b i j=1 :=
  div_self (sub_ne_zero.mpr p)
theorem proj_reverse (b z : Label→F) (i j : Label) : proj b z j i=proj b z i j := by
  unfold proj; rw [←neg_sub (z i),←neg_sub (b i),neg_div_neg_eq]

namespace Full
variable (u : Full D m b z)
include u

theorem coefficients (i j r : Label) : incidence b i j r ∈ still D := by
  apply (still D).div_mem _ ((still D).sub_mem (u.fixed i) (u.fixed j))
  apply (still D).sub_mem <;> split <;> first | exact (still D).one_mem | exact (still D).zero_mem

theorem average (p : b i≠b j) (q : b k≠b l)
    (e : proj b z i j + proj b z k l=0) (r : Label) :
    normB m b * (incidence b i j r+incidence b k l r) = 2*beta m b r := by
  have h := u.full (fun r => incidence b i j r+incidence b k l r)
    (fun r => (still D).add_mem (u.coefficients _ _ r) (u.coefficients _ _ r))
    (by rw [sum_add_distrib,incidence.sum,incidence.sum,add_zero])
    (by simp only [add_mul,sum_add_distrib,incidence.test,e]) r
  simpa only [add_mul,sum_add_distrib,incidence.test,proj_self p,proj_self q,one_add_one_eq_two] using h

theorem unique (p : b i≠b j) (q : b k≠b l) (e : proj b z i j = proj b z k l) (r : Label) :
    r=i ∨ r=j ↔ r=k ∨ r=l := by
  have h := u.full (fun r => incidence b i j r-incidence b k l r)
    (fun r => (still D).sub_mem (u.coefficients _ _ r) (u.coefficients _ _ r))
    (by rw [sum_sub_distrib,incidence.sum,incidence.sum,sub_self])
    (by simp only [sub_mul,sum_sub_distrib,incidence.test,e,sub_self]) r
  simp only [sub_mul,sum_sub_distrib,incidence.test,proj_self p,proj_self q,
    sub_self,zero_mul] at h
  have g := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left u.axes)
  rw [←incidence.support p,←incidence.support q,g]
end Full
end Axis
