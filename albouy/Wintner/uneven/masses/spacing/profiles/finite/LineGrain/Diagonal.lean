module

public import LineGrain.Kick

@[expose] public section
namespace LineGrain
noncomputable section
open LineRadial LineVary LineBuild PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]


open Polynomial in
omit [CharZero K] in
lemma cell (c : K) (i j : ℕ) :
    (((strain c)^(i+j)).coeff i).coeff j = (c^2)^i * ((i+j).choose i:K) := by
  rw [strain,add_comm,add_pow,Polynomial.finsetSum_coeff]
  have one (l : ℕ) :
      ((width K * (pin c)^2)^l * height K^(i+j-l) *
        ((i+j).choose l : Biv K)).coeff i =
      (if l = i then 1 else 0) * (((Polynomial.C c)^2)^l *
        Polynomial.X^(i+j-l) * ((i+j).choose l : Polynomial K)) := by
    rw [mul_pow,Polynomial.coeff_mul_natCast,mul_assoc]
    simp only [width,height,pin,RingHom.comp_apply,←Polynomial.C_pow,←Polynomial.C_mul,
      Polynomial.coeff_mul_C,Polynomial.coeff_X_pow]
    by_cases l0 : l=i
    · subst l; simp
    · simp [l0,Ne.symm l0]
  simp only [one]
  rw [sum_eq_single i]
  · simp only [ite_true,one_mul,Nat.add_sub_cancel_left]
    rw [←Polynomial.C_pow,←Polynomial.C_pow,Polynomial.coeff_mul_natCast,
      Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_self,mul_one]
  · intro l _ hl
    simp [hl]
  · intro u
    exact (u (mem_range.mpr (by omega))).elim

omit [CharZero K] in
lemma scalar_cell (a c : K) (i j n : ℕ) (h : i+j=n) :
    ((pin a * (strain c)^n).coeff i).coeff j = a * ((c^2)^i * (n.choose i:K)) := by
  subst n
  change ((Polynomial.C (Polynomial.C a) * _).coeff i).coeff j = _
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,cell]


end

end LineGrain
