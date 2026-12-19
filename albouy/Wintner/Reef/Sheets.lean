module

public import Reef.Plain

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

variable {b : ℂ} {R : Graph} {f g h : ps} {a c : TT}

lemma along_root (u : Tape b R) (e : R (f*f) (a*a)) (d : R g c)
    (z : δ f=g*f) (m : Nonzero a)
    (h : ∀ c, ∀ᶠ x in 𝓝[>] (0:ℝ), DifferentiableAt ℝ (a c) x) : Along a (c*a) := by
  obtain ⟨l,i,j⟩ := u.feed e
  have p := u.add (u.mul d e) (u.mul d e)
  rw [show δ (f*f)=g*(f*f)+g*(f*f) by
    rw [Derivation.leibniz,z,smul_eq_mul];ring] at i
  intro r
  filter_upwards [h r,m r,u.unique i p r,j r] with t v n s q
  rw [s] at q
  have k := v.hasDerivAt
  have y := (k.mul k).unique q
  simp only [Pi.mul_apply,Pi.add_apply] at y ⊢
  have a' : deriv (a r) t=2*(t:ℂ)*(c r t*a r t) := by
    apply mul_right_cancel₀ (mul_ne_zero (show (2:ℂ)≠0 by norm_num) n)
    linear_combination y
  rwa [a'] at k

lemma derivative_over (h : Atom f) (k : IsUnit f) :
    ∃ g, QuotientGerm g ∧ δ f=g*f := by
  obtain ⟨i,j⟩ := k.exists_right_inv
  have m := h.self.derive
  rw [Derivation.leibniz,smul_eq_mul] at m
  have v : QuotientGerm (f * δ f) := by
    have w := (qC (1/2)).mul m
    convert w using 1
    have p : pc (1/2)+pc (1/2) = 1 := by
      rw [←map_add,show (1:ℝ)/2+1/2=1 by ring,map_one]
    linear_combination -(f*δ f)*p
  refine ⟨i*δ f,h.self.pull (mul_ne_zero k.ne_zero k.ne_zero) ?_,?_⟩
  · rw [show f*f*(i*δ f)=(f*i)*(f*δ f) by ring,j,one_mul]
    exact v
  · rw [mul_comm,←mul_assoc f,j,one_mul]

lemma normalized (h : Atom f) (k : f≠0) :
    ∃ n : ℕ, ∃ g : ps, Atom g ∧ IsUnit g ∧ f=px^n*g := by
  let g := PowerSeries.divXPowOrder f
  have p : px^f.order.toNat*g=f := PowerSeries.X_pow_order_mul_divXPowOrder
  refine ⟨_,g,?_,?_,p.symm⟩
  · have n := qpoly ((X:ℝ[X])^f.order.toNat)
    rw [coe_pow,coe_X] at n
    apply (n.mul n).pull (mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero)
      (pow_ne_zero _ PowerSeries.X_ne_zero))
    rw [mul_mul_mul_comm,p]
    exact h.self
  · have z : PowerSeries.Inv_divided_by_X_pow_order k * g = 1 :=
      PowerSeries.Inv_divided_by_X_pow_order_leftInv k
    exact ⟨⟨g,_,(mul_comm _ _).trans z,z⟩,rfl⟩

end Reef
