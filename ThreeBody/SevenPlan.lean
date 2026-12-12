module

public import ThreeBody.SevenCount

/-! # Work and precision formulas for seven bracket refinements -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven
namespace Plan

def bits (b : ℕ) := max b 40
def degree (b : ℕ) := (bits b + 166) / 3
def precision (b : ℕ) := 3 * degree b + ((degree b).log2 + 1) + 80
def steps (b : ℕ) := bits b + 6
def probes (b : ℕ) := 865 + 7 * (bits b + 7)
def products (b : ℕ) := 864 * 397 * (degree b + 1) * (degree b + 2) / 2
def tolerance (b : ℕ) : ℝ := 1 / 2 ^ bits b
def eta (b : ℕ) : ℝ := 1 / 2 ^ (bits b + 34)
def unit (b : ℕ) : ℝ := 1 / 2 ^ precision b

lemma degree_range (b : ℕ) :
    bits b + 164 ≤ 3 * degree b ∧ 3 * degree b ≤ bits b + 166 := by
  unfold degree
  omega

lemma requested (b : ℕ) : tolerance b ≤ (1:ℝ) / 2 ^ b :=
  one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_left b 40))

lemma tolerance_pos (b : ℕ) : 0 < tolerance b := by unfold tolerance; positivity

lemma scale (b : ℕ) : eta b = tolerance b / 2^34 := by
  simp only [eta,tolerance,pow_add]
  ring

lemma shift (b : ℕ) : bits b + 34 ≤ precision b := by
  have := (degree_range b).1
  unfold precision
  omega

lemma term_count (n : ℕ) :
    2 * (∑ i ∈ Finset.range (n+1), (i+1)) = (n+1)*(n+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    ring

/-- Count pairwise coefficient multiplications for 397 convolution nodes
on each of 864 cells, when degrees zero through N are all evaluated. -/
theorem products_eq (b : ℕ) :
    864 * 397 * (∑ i ∈ Finset.range (degree b+1), (i+1)) = products b := by
  have h := term_count (degree b)
  unfold products
  have hh : 864 * 397 * (degree b+1) * (degree b+2) =
      2 * (864 * 397 * (∑ i ∈ Finset.range (degree b+1), (i+1))) := by
    rw [mul_assoc (864*397),←h]
    ring
  rw [hh]
  omega

theorem forty :
    degree 40 = 68 ∧ precision 40 = 291 ∧ products 40 = 828364320 ∧
    probes 40 = 1194 ∧ tolerance 40 < (1:ℝ) / 10^12 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  norm_num [tolerance,bits]

theorem growth (b : ℕ) :
    products b ≤ 19056 * (bits b + 172)^2 ∧ probes b = 7 * bits b + 914 := by
  have h₁ := (degree_range b).2
  have h₂ : 3*(degree b+1) ≤ bits b + 172 := by omega
  have h₃ : 3*(degree b+2) ≤ bits b + 172 := by omega
  have hh := Nat.mul_le_mul h₂ h₃
  constructor
  · unfold products
    have hp : 864*397*(degree b+1)*(degree b+2) ≤ 2*19056*(bits b+172)^2 := by
      linarith only [hh]
    omega
  unfold probes
  omega

end Plan
end Seven

end ThreeBody
