module

public import Moor.Row

@[expose] public section
noncomputable section
namespace Moor
open Set Filter Topology Brine Horizon Jetty
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {A B C₀ E F P Q T H : ps} {a b j c h t : ℝ}
variable {f g l z : ℝ→ℝ} {p q : Deck} {i n k m : ℕ}
open Finset Polynomial

lemma convolution_row (n k : ℕ) (p q:Deck) (a : Bound p (n+3*k)) (b : Bound q (n+3*k)) :
    (convolution p q (n+3*k)).coeff k =
    ∑ x∈antidiagonal n,∑ y∈antidiagonal k,
      (p (x.1+3*y.1)).coeff y.1*(q (x.2+3*y.2)).coeff y.2:=by
  rw [convolution,finsetSum_coeff]
  simp_rw [coeff_mul]
  rw [sum_comm,sum_comm (s:=antidiagonal n)]
  apply sum_congr rfl
  intro y hy
  have l:=mem_antidiagonal.mp hy
  let φ:ℕ×ℕ→ℕ×ℕ:=fun x=>(x.1+3*y.1,x.2+3*y.2)
  have injective : Function.Injective φ := by
    rintro ⟨x,X⟩ ⟨z,Z⟩ h; simpa [φ] using h
  have sub:(antidiagonal n).image φ ⊆ antidiagonal (n+3*k):=by
    intro z h
    obtain ⟨x,w,rfl⟩:=mem_image.mp h
    have i:=mem_antidiagonal.mp w
    rw [mem_antidiagonal];simp only [φ];omega
  rw [←sum_subset sub,sum_image injective.injOn]
  intro x hx h
  have e:=mem_antidiagonal.mp hx
  by_cases l₁:3*y.1 ≤ x.1
  · by_cases l₂:3*y.2 ≤ x.2
    · exact False.elim (h (mem_image.mpr ⟨(x.1-3*y.1,x.2-3*y.2),
        mem_antidiagonal.mpr (by dsimp;omega),Prod.ext (by dsimp [φ];omega) (by dsimp [φ];omega)⟩))
    have t:=b x.2 (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (p:=q x.2) (by omega),mul_zero]
  have t:=a x.1 (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (p:=p x.1) (by omega),zero_mul]

lemma row_mul (a:All f) (b:All g) (n:ℕ) :
    row (fun t=>f t*g t) n=∑ x∈antidiagonal n,row f x.1*row g x.2:=by
  have v:=((head a).mul (head b)).all
  ext k
  rw [←row_eq v ((repr_fits a (n+3*k)).mul (repr_fits b (n+3*k))) le_rfl]
  rw [convolution_row _ _ _ _ (fun i _=>repr_bound a i) (fun i _=>repr_bound b i),map_sum]
  simp only [row,PowerSeries.coeff_mul,PowerSeries.coeff_mk]

end Moor
