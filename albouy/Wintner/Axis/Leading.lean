module

public import Axis.LastTwo

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


theorem pow_small {n : ℕ} (a : r<1) (n0 : 0<n) : r^n<1 := by
  have m := weaker a.le (show 1≤n from n0)
  rw [pow_one] at m
  exact m.trans_lt a

theorem err_max (a : v (x-y)≤r) (b : v (y-z)≤s) : v (x-z)≤max r s :=
  err_trans (a.trans (le_max_left _ _)) (b.trans (le_max_right _ _))

variable [IsAlgClosed E] [CharZero E]
theorem val_small (h : Zone v B) (a : v t<1) (b : v y<1) :
    v (valA v t y-1)<1 := by
  have f := truncate3 (F_cubic h a b) b.le (F₃_error h a).left
  have g := truncate1 (truncate2 f b.le (F₂_error h a).left) b.le (F₁_error h a).left
  exact (err_max g (F₀_error h a).error).trans_lt (max_lt b a)
theorem grad_small (h : Zone v B) (a : v t<1) (b : v y<1) :
    v (gradA v t y-(-1/2))<1 := by
  have f := truncate3 (G_cubic h a b) b.le (G₃_error h a).left
  have g := truncate1 (truncate2 f b.le (G₂_error h a).left) b.le (G₁_error h a).left
  exact (err_max g (G₀_error h a).error).trans_lt (max_lt b a)

namespace Conflict
variable (e : Conflict v A R ξ y P)
include e

omit [IsAlgClosed E] [CharZero E] in
theorem tiny : v (ξ^2)<1 := by rw [map_pow]; exact pow_small e.r (by decide)
omit [IsAlgClosed E] [CharZero E] in
theorem F_eq : v (A.F v (ξ^2) y) = v ξ * v (R.F v (ξ^2) y - P) := by
  rw [←map_mul];exact balance e.potential
omit [IsAlgClosed E] [CharZero E] in
theorem G_eq : v (A.G v (ξ^2) y) = v ξ ^ 3 * v (R.G v (ξ^2) y) := by
  rw [←map_pow,←map_mul];exact balance e.gradient
theorem G_small : v (A.G v (ξ^2) y) ≤ v ξ ^ 3 := by
  rw [e.G_eq]
  simpa only [mul_one] using mul_le_mul_right (R.G_bound e.h e.tiny e.s.le) (v ξ^3)
theorem G_smaller (hz : R.der₀=0) : v (A.G v (ξ^2) y) ≤ v ξ ^ 5 := by
  rw [e.G_eq,show (5:ℕ)=3+2 by decide,pow_add]
  have k := R.G_error e.h e.tiny e.s.le
  rw [hz,sub_zero,map_pow] at k
  exact mul_le_mul_right k _

theorem zeroth : A.m 0=0 := by
  have g : v (A.F v (ξ^2) y-A.m 0)<1 := by
    unfold Cluster.m Cluster.F
    simp only [pow_zero,mul_one,←Finset.sum_sub_distrib]
    apply v.map_sum_lt one_ne_zero
    intro i hi
    rw [←mul_sub_one]
    exact mulLittle (e.h.le (A.hw i hi)) (val_small e.h
      (mulLittle (e.h.le (A.ha i hi)) e.tiny) (mulLittle (e.h.le (A.hp i hi)) e.s))
  have f : v (A.F v (ξ^2) y)<1 := by
    rw [e.F_eq,←map_mul]
    exact littleMul e.r (v.map_sub_le (R.F_bound e.h e.tiny e.s.le) (e.h.le e.fixed))
  exact e.h.small (A.m_fixed 0) (by simpa using v.map_sub_lt f g)

theorem first : A.m 1=0 := by
  have g : v (A.G v (ξ^2) y-A.m 1*(-1/2))<1 := by
    unfold Cluster.m Cluster.G
    simp only [pow_one,Finset.sum_mul,←Finset.sum_sub_distrib]
    apply v.map_sum_lt one_ne_zero
    intro i hi
    rw [←mul_sub]
    exact mulLittle (e.h.le (B.mul_mem (A.hw i hi) (A.hp i hi))) (grad_small e.h
      (mulLittle (e.h.le (A.ha i hi)) e.tiny) (mulLittle (e.h.le (A.hp i hi)) e.s))
  have f := e.G_small.trans_lt (pow_small e.r (by decide))
  have d := v.map_sub_lt f g
  rw [sub_sub_cancel,map_mul,map_div₀,e.h.two,v.map_neg,map_one,div_one,mul_one] at d
  exact e.h.small (A.m_fixed 1) d

theorem lead : (3≤A.set.card ∧ A.m 2≠0) ∨ (A.set.card=4 ∧ A.m 2=0 ∧ A.m 3≠0) := by
  have d : ¬ (∀ j<A.set.card, A.m j=0) := different_moments A.ne A.inj A.wn
  have k := A.cap
  have a := e.zeroth
  have b := e.first
  have c : 3≤A.set.card := by
    by_contra! f
    apply d;intro j hj
    have : j≤1 := by omega
    interval_cases j <;> assumption
  by_cases p : A.m 2=0
  · have v' : A.set.card=4 := by
      by_contra n;apply d;intro j hj
      have : j≤2 := by omega
      interval_cases j <;> assumption
    refine Or.inr ⟨v',p,fun q => d ?_⟩
    intro j hj
    have : j≤3 := by omega
    interval_cases j <;> assumption
  exact Or.inl ⟨c,p⟩
end Conflict
end Axis
