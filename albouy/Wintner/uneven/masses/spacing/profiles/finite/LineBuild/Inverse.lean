module

public import LineBuild.Bank

@[expose] public section
namespace LineBuild
noncomputable section
open LineRadial LineVary PowerSeries Finset
variable {A : Type} [CommRing A]


def entry (b : Bank A) (t : A⟦X⟧) : ℕ → A
  | 0 => 1
  | n+1 => -b.unit (2*(n+1)) * ∑ j∈range (n+1),
      (2*((n-j:ℕ):A)+3*((j+1:ℕ):A))*coeff (j+1) t*entry b t (n-j)
termination_by n => n
decreasing_by omega

def inverse (b : Bank A) (t : A⟦X⟧) := PowerSeries.mk (entry b t)

lemma rec_step (b : Bank A) (t : A⟦X⟧) (n : ℕ) :
    coeff (n+1) (inverse b t) = -b.unit (2*(n+1)) * ∑ j∈range (n+1),
      (2*((n-j:ℕ):A)+3*((j+1:ℕ):A))*coeff (j+1) t*coeff (n-j) (inverse b t) := by
  simp only [inverse,coeff_mk]
  rw [entry]

lemma rec_zero (b : Bank A) (t : A⟦X⟧) : coeff 0 (inverse b t)=1 := by
  rw [inverse,coeff_mk,entry]

lemma inverse_eq (b : Bank A) {t : A⟦X⟧} (t0 : coeff 0 t=1) :
    LineRadial.eq 3 t (inverse b t)=0 := by
  apply PowerSeries.ext
  intro i
  rw [LineRadial.expand_eq,map_zero]
  cases i with
  | zero => simp
  | succ n =>
    rw [sum_range_succ',Nat.sub_zero,Nat.cast_zero,t0,mul_zero,add_zero,mul_one,rec_step]
    simp only [Nat.succ_sub_succ_eq_sub]
    have z:=b.cancel (2*(n+1)) (by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat] at z
    rw [← mul_assoc (2*((n+1:ℕ):A)),mul_neg,z,neg_one_mul,Nat.cast_ofNat,add_neg_cancel]

lemma common_inverse (b : Bank A) {t u : A⟦X⟧} {n : ℕ} (e : Agree n t u) :
    Agree n (inverse b t) (inverse b u) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i prev =>
    intro l
    cases i with
    | zero => rw [rec_zero,rec_zero]
    | succ k =>
      rw [rec_step,rec_step]
      congr 1
      apply sum_congr rfl
      intro j h
      have:=mem_range.mp h
      rw [e _ (by omega),prev (k-j) (by omega) (by omega)]

end

end LineBuild
