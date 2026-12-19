module

public import Axis.RegularSum

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


open Finset
namespace Rest
theorem loc (a : R.Radial) (i : ι) (hi : i∈R.set) (t : E) :
    R.z t 0 i=R.a i*(1+t) := by
  rw [z,a i hi]; ring

theorem all_fixed (a : R.Radial) (v : Valuation E Γ) (t : E)
    (u : ∀ j<R.set.card, R.m j =0) : R.F v t 0 = R.val₀ := by
  have e := low_moments (x:=fun i => η (R.a i)) (a:=fun i => R.w i*R.a i) u
  have f (t : E) : R.F v t 0=0 := by
    refine (sum_congr rfl ?_).trans (e (axial v t))
    intro i hi
    rw [loc a i hi,(R.ha i hi).radial_eq]
    exact (mul_assoc _ _ _).symm
  apply (f t).trans
  refine (e (fun x => 1/(1+x))).symm.trans (sum_congr rfl ?_)
  intro i hi
  have n := (R.ha i hi).nz
  have eq : 1/(1+η (R.a i))=1-(R.a i)^2 := by
    have q : (1-(R.a i)^2)*(1+η (R.a i))=1 := by unfold η;field_simp [n];ring
    exact (div_eq_iff (right_ne_zero_of_mul (q ▸ one_ne_zero))).mpr q.symm
  rw [eq,mul_assoc]

variable [CharZero E] [IsAlgClosed E]
theorem cubic (a : R.Radial) (h : Zone v B) (l : v t<1) :
    v (R.F v t 0-
      (R.val₀+R.m 0*t+(R.m 1*(3/2))*t^2+((R.m 1+5*R.m 2)/2)*t^3)) ≤ v t^4 := by
  unfold F m val₀
  simp only [div_eq_mul_inv,sum_mul,mul_sum,←sum_add_distrib,pow_zero,pow_one]
  apply errors
  intro i hi
  have e := noAmplify (h.le (R.hw i hi)) ((R.ha i hi).radial_cubic h l)
  rw [loc a i hi]
  convert e using 2; ring

theorem quadratic (a : R.Radial) (h : Zone v B) (l : v t<1) :
    v (R.F v t 0-(R.val₀+R.m 0*t+(R.m 1*(3/2))*t^2)) ≤ v t^3 := by
  have m₁ := h.le (R.m_fixed 1)
  have m₂ := h.le (R.m_fixed 2)
  exact truncate3 (cubic a h l) l.le (by bnd h)

theorem linear_radial (a : R.Radial) (h : Zone v B) (l : v t<1) :
    v (R.F v t 0-(R.val₀+R.m 0*t)) ≤ v t^2 := by
  have m := h.le (R.m_fixed 1)
  exact truncate2 (quadratic a h l) l.le (by bnd h)
end Rest
end Axis
