module

public import Axis.Cancel
public import Four.Relation

/-! The physical label constraints in dimension four. -/
@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] {D : Derivation ℤ F F}

variable {m b z : Label→F} {i j k l : Label}


def normB (m b : Label→F) := ∑ i, m i*b i^2

def NoRelation (D : Derivation ℤ F F) (b z : Label→F) :=
  ∀ (c : Label→F), (∀ i, c i∈still D) → (∑ i,c i)=0 →
    (∑ i,c i*b i)=0 → (∑ i,c i*z i)=0 → ∀ i, c i=0

structure Full (D : Derivation ℤ F F) (m b z : Label→F) : Prop where
  mass : ∀ i, m i∈still D
  fixed : ∀ i, b i∈still D
  nz : ∀ i, m i≠0
  axes : normB m b ≠ 0
  center : ∑ i,m i*b i=0
  mean : ∑ i,m i*z i=0
  orth : ∑ i,m i*b i*z i=0
  free : NoRelation D b z

def beta (m b : Label→F) (i : Label) := m i*b i

namespace Full
variable (u : Full D m b z)
include u

theorem norm_fixed : normB m b ∈ still D :=
  sum_mem (fun i _ => (still D).mul_mem (u.mass i) ((still D).pow_mem (u.fixed i) _))

theorem full (c : Label→F) (h : ∀ i, c i∈still D)
    (s : ∑ i,c i=0) (x : ∑ i,c i*z i=0) (i : Label) :
    normB m b * c i = (∑ j, c j * b j) * beta m b i := by
  let K := ∑ j, c j * b j
  have k : K∈still D := sum_mem fun j _ => (still D).mul_mem (h j) (u.fixed j)
  let d (j : Label) := normB m b * c j - K * beta m b j
  apply sub_eq_zero.mp
  apply u.free d _ _ _ _ i
  · exact fun j => (still D).sub_mem ((still D).mul_mem u.norm_fixed (h j))
      ((still D).mul_mem k ((still D).mul_mem (u.mass j) (u.fixed j)))
  · simp only [d,beta,sum_sub_distrib,←mul_sum,s,u.center,mul_zero,sub_self]
  · simp only [d,beta,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
    simp only [normB,K,pow_two]
    ring
  simp only [d,beta,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum,x]
  have q := u.orth
  simp only [mul_assoc] at q
  rw [q,mul_zero,mul_zero,sub_self]
end Full
end Axis
