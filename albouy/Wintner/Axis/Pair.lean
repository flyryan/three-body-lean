module

public import Axis.Basis

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [CharZero F] {D : Derivation ℤ F F}

variable {S : Finset ι} {x d w : ι → F} {i j : ι}
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {φ : F →+* E} {J : E}

omit [CharZero F] in
theorem active_nonzero {x d : F} (e : d^2=1+x^2) (l : v (φ d)<1) : x≠0 := by
  intro n
  have a := congrArg v (congrArg φ e)
  rw [n,map_pow,zero_pow (by decide : 2≠0),add_zero,map_one,map_one,map_pow] at a
  exact (pow_small l (by decide : 0<2)).ne a

omit [CharZero F] in
theorem Sheet.distinct (u : Sheet D S x d w)
    (h : Zone v B) (m : ∀ r∈still D, φ r ∈ B) (p : i∈S) (q : j∈S) (n : i≠j)
    (l : v (φ (d i))<1) (k : v (φ (d j))<1) :
    x i*D (x j) ≠ x j*D (x i) := by
  intro eq
  have g : x i/x j ∈ still D := by
    rw [still_iff,D.leibniz_div,smul_eq_mul (x j),smul_eq_mul (x i),eq,sub_self,smul_zero]
  have C := m _ g
  have Z := active_nonzero (u.roots j q) k
  have e : 1-(x i/x j)^2=(d i)^2-(x i/x j)^2*(d j)^2 := by
    rw [u.roots i p,u.roots j q];field_simp;ring
  have s := congrArg φ e
  simp only [map_one,map_sub,map_mul,map_pow] at s
  have z := h.small (B.sub_mem B.one_mem (B.pow_mem C 2)) (by
    rw [s]
    apply v.map_sub_lt
    · rw [map_pow]; exact pow_small l (by decide)
    · exact mulLittle (bpow 2 (h.le C))
        (by rw [map_pow];exact pow_small k (by decide) : v (φ (d j)^2)<1) )
  have b : 1-(x i/x j)^2=0 := φ.injective (by rw [map_sub,map_one,map_pow,map_zero];exact z)
  rw [sub_eq_zero,div_pow,eq_div_iff (pow_ne_zero 2 Z),one_mul] at b
  exact n (u.points p q b.symm)
end Axis
