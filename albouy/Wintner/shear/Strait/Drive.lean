module

public import Strait.Tag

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

lemma convolve (f g : ps) (n : ℕ) :
    atₚ n (f*g)=∑ k∈range (n+1),atₚ k f * atₚ (n-k) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => atₚ i f * atₚ j g) n

lemma differential (h : d^3*f^2=1) : 2*d*δ f+3*δ d*f=0 := by
  have eq := congrArg δ h
  simp only [Derivation.leibniz,smul_eq_mul, PowerSeries.derivative_pow,Derivation.map_one_eq_zero,
    Nat.cast_ofNat] at eq
  change d ^ 3 * (2 * f ^ 1 * δ f) + f ^ 2 * (3 * d ^ 2 * δ d) = 0 at eq
  have k : (2*d*δ f+3*δ d*f)*(d^2*f)=0 := by linear_combination eq
  have hd : d≠0 := fun g => by simp [g] at h
  have hf : f≠0 := fun g => by simp [g] at h
  exact (mul_eq_zero.mp k).resolve_right (by exact mul_ne_zero (pow_ne_zero _ hd) hf)

def weight (n k : ℕ) := -(3*((k:ℝ)+1)+2*((n-k:ℕ):ℝ))/(2*(n+1:ℝ))

lemma drive (h : d^3*f^2=1) (h₀ : atₚ 0 d=1) (n : ℕ) :
    atₚ (n+1) f = ∑ k∈range (n+1),weight n k*(atₚ (k+1) d * atₚ (n-k) f) := by
  have e := congrArg (atₚ n) (differential h)
  rw [mul_assoc,mul_assoc (3:ps),map_add,map_zero,show (2:ps)=pc 2 by exact (map_ofNat pc 2).symm,
    show (3:ps)=pc 3 by exact (map_ofNat pc 3).symm,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul] at e
  rw [convolve,convolve] at e
  have t :
      (∑ k∈range (n+1),atₚ k d * atₚ (n-k) (δ f)) =
      (∑ k∈range (n+1),atₚ (k+1) d * (atₚ (n-k) f * ((n-k:ℕ):ℝ))) +
      atₚ (n+1) f * ((n:ℝ)+1) := by
    rw [sum_range_succ',sum_range_succ,h₀,one_mul,Nat.sub_zero,PowerSeries.coeff_derivative,
      Nat.sub_self,Nat.cast_zero,mul_zero,mul_zero,add_zero]
    congr 1
    apply sum_congr rfl
    intro k hk
    have b : n-k=n-(k+1)+1 := by have := mem_range.mp hk; omega
    rw [PowerSeries.coeff_derivative,b,Nat.cast_add,Nat.cast_one]
  rw [t] at e
  simp only [PowerSeries.coeff_derivative] at e
  apply mul_left_cancel₀ (show (2:ℝ)*(n+1)≠0 by positivity)
  have u : (2:ℝ)*(n+1)*(∑ k∈range (n+1),weight n k*(atₚ (k+1) d * atₚ (n-k) f))
      = -3*(∑ k∈range (n+1),(atₚ (k+1) d * ((k:ℝ)+1))*atₚ (n-k) f)
        -2*(∑ k∈range (n+1),atₚ (k+1) d * (atₚ (n-k) f * ((n-k:ℕ):ℝ))) := by
    simp only [Finset.mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    unfold weight
    field_simp
    ring
  rw [u]
  linear_combination e

end Strait
