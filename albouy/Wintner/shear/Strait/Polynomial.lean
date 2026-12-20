module

public import Strait.Drive

@[expose] public section
noncomputable section
namespace Strait
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable {f g d w : ps} {E A : ι→ι→ps}

/-- The leading secant coefficient. At β this is the coefficient of uⁿ in
    (1+2βu+(1+β²)u²)⁻³ᐟ². -/
def wave : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => C (-3) * Polynomial.X
  | n+2 => C (2*weight (n+1) 0) * (wave (n+1)*Polynomial.X)
      + C (weight (n+1) 1) * (wave n*(1+Polynomial.X^2))

def peak (n : ℕ) := (-1:ℝ)^n*(n+1:ℝ)*(n+2:ℝ)/2

lemma peak_step (n : ℕ) :
    peak (n+2) = 2*weight (n+1) 0 * peak (n+1) + weight (n+1) 1 * peak n := by
  simp only [peak,weight,Nat.sub_zero,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat,
    Nat.cast_one,pow_add]
  field_simp
  ring

lemma wave_degrees (n : ℕ) : (wave n).natDegree ≤ n ∧ (wave n).coeff n=peak n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [wave,peak]
  | one => norm_num [wave,peak]
  | more n b a =>
    have c : (wave (n+1) * Polynomial.X).natDegree ≤ (n+1)+1 :=
      natDegree_mul_le.trans (Nat.add_le_add a.1 (show (Polynomial.X : Polynomial ℝ).natDegree≤1 by simp))
    have d : (1+(Polynomial.X : Polynomial ℝ)^2).natDegree ≤ 2 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    have g : (wave n*(1+Polynomial.X^2)).natDegree ≤ n+2 :=
      natDegree_mul_le.trans (Nat.add_le_add b.1 d)
    rw [wave]
    refine ⟨natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans c)
        ((natDegree_C_mul_le _ _).trans g),?_⟩
    rw [coeff_add,coeff_C_mul,coeff_C_mul,
      coeff_mul_add_eq_of_natDegree_le a.1 (show (Polynomial.X : Polynomial ℝ).natDegree≤1 by simp),
      coeff_mul_add_eq_of_natDegree_le b.1 d,a.2,b.2,peak_step]
    rw [coeff_add,coeff_one]
    norm_num

lemma wave_ne (n : ℕ) : wave n≠0 := by
  intro e
  have h := (wave_degrees n).2.symm
  rw [e,coeff_zero] at h
  have u : peak n≠0 := by
    unfold peak
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by simp) (by positivity)) (by positivity))
      (by norm_num)
  exact u h

def Regular (N : ℕ) (β : ℝ) : Prop := ∀ k<N,(wave k).eval β≠0

theorem finite_bad (N : ℕ) : Set.Finite {β : ℝ | ¬Regular N β} := by
  apply (Finset.finite_toSet ((range N).biUnion fun n => (wave n).roots.toFinset)).subset
  intro β h
  change ¬ Regular N β at h
  unfold Regular at h
  push Not at h
  obtain ⟨n,hn,e⟩ := h
  exact mem_biUnion.mpr ⟨n,mem_range.mpr hn,Multiset.mem_toFinset.mpr
    ((mem_roots (wave_ne n)).mpr e)⟩

end Strait
