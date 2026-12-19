module

public import Axis.PairWeights

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {D : Derivation ℤ F F}

variable {m b z : Label→F} {i j k l : Label}

namespace Full
variable (u : Full D m b z)
include u


theorem adjacent (d : All i j k l) (p : Mate m b z i j i k) : b l=0 := by
  have h := u.average p.1 p.2.1 p.2.2.1 l
  rw [incidence.miss b d.il.symm d.jl.symm,incidence.miss b d.il.symm d.kl.symm,
    add_zero,mul_zero] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (by norm_num))).resolve_left (u.nz l)

omit [IsStrictOrderedRing F] in
theorem separate (d : All i j k l) (p : Mate m b z i j k l) :
    2 * (m i*b i) * (b i-b j) = normB m b := by
  have h := u.average p.1 p.2.1 p.2.2.1 i
  rw [incidence.fst b d.ij,incidence.miss b d.ik d.il,add_zero,beta] at h
  rw [←h,mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr p.1),mul_one]

theorem adjacent_eq (M : ∀ n, 0<m n) (d : All i j k l)
    (p : Mate m b z i j i k) :
    m j=m k ∧ |b i-b j|=|b i-b k| := by
  have J := u.average p.1 p.2.1 p.2.2.1 j
  have K := u.average p.1 p.2.1 p.2.2.1 k
  rw [incidence.snd b d.ij,incidence.miss b d.ij.symm d.jk,add_zero,beta] at J
  rw [incidence.snd b d.ik,incidence.miss b d.ik.symm d.jk.symm,zero_add,beta] at K
  have h := u.center
  rw [d.sum,u.adjacent d p,mul_zero,add_zero,←add_assoc] at h
  have ej : 2*(m j*b j)*(b i-b j) = -normB m b := by
    rw [←J,mul_neg,neg_mul,mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr p.1),mul_one]
  have ek : 2*(m k*b k)*(b i-b k) = -normB m b := by
    rw [←K,mul_neg,neg_mul,mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr p.2.1),mul_one]
  have e := equal_masses (M i) (M j) (M k) p.1 p.2.1 (ratios u.axes h ej ek) p.2.2.2
  have w := p.2.2.2
  unfold share at w
  rw [e,div_eq_div_iff (abs_ne_zero.mpr (sub_ne_zero.mpr p.1))
    (abs_ne_zero.mpr (sub_ne_zero.mpr p.2.1))] at w
  exact ⟨e, (mul_left_cancel₀ (mul_ne_zero (u.nz i) (u.nz k)) w).symm⟩

end Full
end Axis
