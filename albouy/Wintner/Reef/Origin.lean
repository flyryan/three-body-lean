module

public import Reef.Saturate
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

def embed : ℝ →+* TT where
  toFun := real
  map_zero' := by ext; simp [real]
  map_one' := by ext; simp [real]
  map_add' := by intros;ext;simp [real]
  map_mul' := by intros;ext;simp [real]

def paint (b : ℂ) := eval₂RingHom embed (point b)

def Origin (b : ℂ) : Graph := fun x y => ∃ p : ℝ[X], x=p ∧ y=paint b p

variable {p q : ℝ[X]} {b : ℂ}

lemma paint_C (b : ℂ) (r : ℝ) : paint b (C r) = real r :=
  eval₂_C _ _

lemma paint_X (b : ℂ) : paint b X = point b :=
  eval₂_X _ _

lemma point_along (b : ℂ) : Along (point b) 1 := by
  intro c
  filter_upwards with u
  have d : HasDerivAt (fun x:ℝ => (x:ℂ)) 1 u := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' u).ofReal_comp
  convert ((d.mul d).const_add b) using 1
  · ext; simp only [point,pow_two,Pi.mul_apply]
  · simp only [Pi.one_apply];ring

lemma paint_feed (b : ℂ) (p : ℝ[X]) : Along (paint b p) (paint b (derivative p)) := by
  induction p using Polynomial.induction_on with
  | C r => rw [derivative_C,map_zero,paint_C]; exact .const r
  | add p q a g =>
    rw [map_add,map_add,map_add]
    exact a.add g
  | monomial n r d =>
    rw [pow_succ,←mul_assoc,derivative_mul,derivative_X,map_add,map_mul (paint b) _ X,map_mul (paint b) _ X,map_mul (paint b) _ 1,
      paint_X,map_one]
    exact d.mul (point_along b)

lemma Origin.simple (b : ℂ) : Pure (Origin b) := by
  rintro I h f ⟨a,p,rfl,rfl⟩ n y
  induction p using WellFounded.induction (measure natDegree).wf with
  | h p ih =>
    by_cases z : derivative p=0
    · have e := eq_C_of_derivative_eq_zero z
      rw [e,coe_C] at y n
      have m : Dom (Origin b) (pc (p.coeff 0)⁻¹) := ⟨_,_, (coe_C _).symm,rfl⟩
      have k : p.coeff 0≠0 := fun i => n (by rw [i,map_zero])
      simpa only [←map_mul,inv_mul_cancel₀ k,map_one] using h.mul m y
    · have u : p.natDegree≠0 := by
        intro l
        exact z (by rw [eq_C_of_natDegree_eq_zero l,derivative_C])
      apply ih (derivative p) (natDegree_derivative_lt u) (poly_ne z)
      simpa only [PowerSeries.derivative_coe] using h.der y

lemma Origin.tape (b : ℂ) : Tape b (Origin b) := by
  refine ⟨fun r => ⟨C r, (coe_C _).symm,(paint_C b r).symm⟩,
    ⟨X,coe_X.symm,(paint_X b).symm⟩,?_,?_,?_,?_,?_,simple b⟩
  · rintro _ _ _ _ ⟨p,rfl,rfl⟩ ⟨q,rfl,rfl⟩
    exact ⟨p+q,(coe_add _ _).symm,(map_add _ _ _).symm⟩
  · rintro _ _ ⟨p,rfl,rfl⟩
    exact ⟨-p,(coe_neg _).symm,(map_neg _ _).symm⟩
  · rintro _ _ _ _ ⟨p,rfl,rfl⟩ ⟨q,rfl,rfl⟩
    exact ⟨p*q,(coe_mul _ _).symm,(map_mul _ _ _).symm⟩
  · rintro _ _ ⟨p,rfl,rfl⟩
    exact ⟨_,⟨derivative p,PowerSeries.derivative_coe _,rfl⟩,paint_feed _ _⟩
  · rintro _ ⟨p,h,rfl⟩
    rw [show p=0 by by_contra n;exact poly_ne n h.symm,map_zero]
    exact .refl _

end Reef
