module

public import ThreeBody.SevenScan

/-! # Rounding, separation and the concrete forty-bit budget -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven.Plan

/-- The lower integer midpoint is inside both integer endpoints,
including on negative intervals or an odd sum of endpoints. -/
theorem midpoint (x y : ℤ) (h : x ≤ y) : x ≤ (x+y)/2 ∧ (x+y)/2 ≤ y := by omega

theorem endpoint_error {s t : ℝ} {x y : ℤ} {n : ℕ}
    (hx : (x:ℝ)*unit n ≤ s) (hy : s ≤ (y:ℝ)*unit n)
    (hw : (y:ℝ)*unit n - (x:ℝ)*unit n ≤ radius n)
    (ht : t = (((x+y)/2 : ℤ):ℝ)*unit n) : |s-t| ≤ radius n := by
  have hu : 0 < unit n := by unfold unit; positivity
  have h : x ≤ y := by
    have hh := (mul_le_mul_iff_left₀ hu).mp (hx.trans hy)
    exact_mod_cast hh
  obtain ⟨ha,hb⟩ := midpoint _ _ h
  have h₁ := mul_le_mul_of_nonneg_right (show (x:ℝ) ≤ (((x+y)/2:ℤ):ℝ) by exact_mod_cast ha) hu.le
  have h₂ := mul_le_mul_of_nonneg_right (show (((x+y)/2:ℤ):ℝ) ≤ (y:ℝ) by exact_mod_cast hb) hu.le
  rw [ht]
  apply abs_le.mpr
  constructor <;> linarith only [hx,hy,hw,h₁,h₂]

/-- Integer output endpoints at the proposed fractional precision
realize exactly the planned dyadic radius. -/
theorem exact_width (n : ℕ) : 2^(precision n - bits n - 1) * unit n = tolerance n / 2 := by
  have hp : precision n = (precision n - bits n - 1) + (bits n + 1) := by
    have := shift n
    omega
  rw [unit,tolerance]
  conv_lhs => arg 2; arg 2; arg 2; rw [hp]
  rw [pow_add (2:ℝ) (precision n - bits n - 1),pow_succ (2:ℝ) (bits n)]
  field_simp

variable {D : Distances} {τ : ℝ → ℝ} {accept : Pair → Index → Prop} {n : ℕ}

/-- The numerical separation check needs a margin as well as strict
ordering. This is automatic from any verified wider time windows with
mutual gaps at least twice the target width. -/
theorem Scan.separated (S : Scan n D τ accept)
    (h : ∀ u ∈ Events D, ∀ v ∈ Events D, u.2 < v.2 → 2*tolerance n ≤ v.2-u.2)
    {i j : Fin 7} (hij : i < j) :
    let A := S.target i
    let B := S.target j
    A.time A.run.1 + tolerance n/2 < B.time B.run.1 - tolerance n/2 := by
  obtain ⟨t,ho,he,ha⟩ := S.complete
  have ht (k : Fin 7) : ((data k).pair,t k) ∈ Events D := he.symm ▸ mem_range_self k
  have hh : 2*tolerance n ≤ t j-t i := h _ (ht i) _ (ht j) (ho hij)
  dsimp only
  linarith only [hh,(abs_lt.mp (ha i).1).1,(abs_lt.mp (ha j).1).2]

/-- This counts multiplication terms in the 397 series products on each
of 864 cells, and limits the number of endpoint and midpoint evaluations.
No estimate for elapsed runtime or work preparing the certificate. -/
theorem Scan.forty_bits (S : Scan 40 D τ accept) :
    (Events D).ncard = 7 ∧ {w : Pair × Index | accept w.1 w.2}.ncard = 7 ∧
    (865 + ∑ i, (S.target i).run.2) ≤ 1194 ∧
    864 * 397 * (∑ i ∈ Finset.range (degree 40+1), (i+1)) = 828364320 ∧
    ∃ t : Fin 7 → ℝ, StrictMono t ∧
      Events D = range (fun i => ((data i).pair,t i)) ∧
      ∀ i, let A := S.target i
           |t i-A.time A.run.1| < (1:ℝ)/2^41 ∧
           |D (data i).pair (t i)-A.gap A.run.1| < (1:ℝ)/2^41 := by
  obtain ⟨t,ho,he,ha⟩ := S.complete
  have hh := S.work
  rw [forty.2.2.2.1] at hh
  refine ⟨S.seven,S.accepted_count,hh,(products_eq _).trans forty.2.2.1,t,ho,he,?_⟩
  have hs : tolerance 40 / 2 = (1:ℝ)/2^41 := by norm_num [tolerance,bits]
  rw [←hs]
  exact ha

end Seven.Plan

end ThreeBody
