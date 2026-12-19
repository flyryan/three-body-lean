module

public import Horizon.Roots

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

abbrev Hull := integralClosure ℝ[X] ps

def embed : ℝ[X] →+* Hull := algebraMap ℝ[X] Hull

lemma to_series (p : ℝ[X]) : (algebraMap ℝ[X] ps p)=(p:ps) := by
  rw [PowerSeries.algebraMap_apply']
  simp

lemma to_poly (p : ℝ[X]) : (embed p : ps)=(p:ps) := to_series p
lemma curve_series (g : Profile) : (curve g : ps)=poly g := by
  have h : ((2:ℝ[X]) : ps)=2 := by rw [←one_add_one_eq_two,coe_add,coe_one,one_add_one_eq_two]
  simp [curve,poly,h]
lemma tangent_series (g : Profile) : (tangent g : ps)=first g := by
  simp [tangent,first]

lemma integral_denom (g : Profile) : IsIntegral ℝ[X] (denom g) := by
  by_cases h : ∃ r, ∃ d, Branch g d r
  · apply IsIntegral.of_pow (n:=2) (by decide)
    rw [h.choose_spec.choose_spec.actual.square,←curve_series,←to_series]
    exact isIntegral_algebraMap
  · simp [denom,invr,h]
    exact isIntegral_zero

def lifted (g : Profile) : Hull := ⟨denom g,integral_denom g⟩

lemma lifted_sq {g : Profile} (a : Branch g (denom g) (invr g)) :
    lifted g ^ 2=embed (curve g) := by
  apply Subtype.ext
  change denom g ^ 2=(embed (curve g) : ps)
  rw [to_poly,a.square,curve_series]

/-- A polynomial vanishing test extends to an integral ring of all the
chosen square roots, with no choice of analytic continuation. -/
theorem place (z : ℂ) : ∃ P : Ideal Hull, P.IsPrime ∧ ∀ q : ℝ[X],
    embed q∈P ↔ aeval z q=0 := by
  let e := (aeval z : ℝ[X] →ₐ[ℝ] ℂ).toRingHom
  let I := RingHom.ker e
  have k : I.IsPrime := RingHom.ker_isPrime e
  have d : Ideal.under ℝ[X] (⊥ : Ideal Hull) ≤ I := by
    intro p h
    have g : embed p = 0 := Ideal.mem_bot.mp h
    have w : p=0 := Polynomial.coe_injective (R:=ℝ) (by rw [←to_poly,g,coe_zero];rfl)
    rw [w]; exact Ideal.zero_mem _
  obtain ⟨Q,_,p,u⟩ := I.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal Hull) d
  refine ⟨Q,p,fun r => ?_⟩
  change r∈Ideal.under ℝ[X] Q ↔ r∈I
  rw [u]

end Horizon
