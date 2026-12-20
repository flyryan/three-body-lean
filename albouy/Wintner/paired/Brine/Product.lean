module

public import Brine.Top

@[expose] public section
noncomputable section
namespace Brine
open Set Filter Topology Polynomial Horizon Finset
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {n k l m : ℕ} {a b c : ℝ} {f g h : ℝ → ℝ} {p q : Deck}
variable {A B C₀ : ps}
lemma Read.mul (a : Read f A) (b : Read g B) : Read (fun t=>f t*g t) (A*B) := by
  intro n
  obtain ⟨p,h,lp,r⟩:=a n
  obtain ⟨q,c,lq,d⟩:=b n
  refine ⟨_,h.mul c,lp.product lq,fun i e=>?_⟩
  rw [convolution,finsetSum_coeff,PowerSeries.coeff_mul]
  let φ : ℕ × ℕ → ℕ × ℕ := fun x=>(3*x.1,3*x.2)
  have j : Function.Injective φ := by rintro ⟨_,_⟩ ⟨_,_⟩ h; simp [φ] at h;exact Prod.ext h.1 h.2
  have sub : (antidiagonal i).image φ ⊆ antidiagonal (3*i) := by
    intro x t
    obtain ⟨y,w,rfl⟩:=mem_image.mp t
    have m:=mem_antidiagonal.mp w
    rw [mem_antidiagonal]
    dsimp [φ]
    omega
  rw [←sum_subset sub, sum_image j.injOn]
  · refine sum_congr rfl fun x hx=>?_
    have z:=mem_antidiagonal.mp hx
    have u : 3*x.1≤n := by omega
    have v : 3*x.2≤n := by omega
    have w:=lp _ u
    have g:=lq _ v
    dsimp [φ]
    rw [←z,coeff_mul_add_eq_of_natDegree_le (by omega : (p (3*x.1)).natDegree≤x.1)
      (by omega : (q (3*x.2)).natDegree≤x.2),r _ u,d _ v]
  · intro x hx e₀
    have z:=mem_antidiagonal.mp hx
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt natDegree_mul_le
    have u:=lp x.1 (by omega)
    have v:=lq x.2 (by omega)
    by_contra k
    exact e₀ (mem_image.mpr ⟨((p x.1).natDegree,(q x.2).natDegree),
      mem_antidiagonal.mpr (by dsimp;omega),Prod.ext (by dsimp [φ];omega) (by dsimp [φ];omega)⟩)

lemma Read.pow (a : Read f A) (k : ℕ) : Read (fun t=>f t^k) (A^k) := by
  induction k with
  | zero=>simpa using fixed 1
  | succ k h=>simpa only [pow_succ] using h.mul a

end Brine
