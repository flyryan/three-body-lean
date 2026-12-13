module

public import ThreeBody.SpaceSeriesTerm
public import ThreeBody.SpaceJetEquation

/-! # A real finite recurrence for every coefficient of the holomorphic disk solution -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Metric
variable {M : Masses} {e δ : ℝ} {x : Sphere}
  {A : Sphere [×8]→L[ℝ] Sphere} {B : Sphere [×10]→L[ℝ] Sphere}
  {F : ℂ → ComplexState} {a : ℕ → ComplexState}

lemma disk_differentiable
    (hd : ∀ z : ℂ, ‖z‖ < 1 →
      HasDerivAt F (((δ:ℂ) / (1 - z^2)) • complexField A B (F z)) z) :
    DifferentiableOn ℂ F (ball 0 1) := by
  intro z hz
  exact (hd z (by simpa [mem_ball] using hz)).differentiableAt.differentiableWithinAt

lemma disk_balance
    (hd : ∀ z : ℂ, ‖z‖ < 1 →
      HasDerivAt F (((δ:ℂ) / (1 - z^2)) • complexField A B (F z)) z)
    (n : ℕ) (i : Coord) :
    ((n:ℂ)+1) * discCoeff F (n+1) i = ((n-1:ℕ):ℂ) * discCoeff F (n-1) i +
      (δ:ℂ) * discCoeff (fun z => complexField A B (F z) i) n := by
  have hf := disk_differentiable hd
  rw [← discCoeff_apply hf,← discCoeff_apply hf]
  exact discCoeff_balance ((discCoord_diff hf i).analyticAt (ball_mem_nhds _ zero_lt_one))
    (fun z hz => hasDerivAt_pi.mp (hd z hz) i) n

theorem seriesTerm_discCoeff
    (hr : ∀ v : Sphere, complexField A B (encode v) = encode (sphereField M e v))
    (hx : F 0 = encode x)
    (hd : ∀ z : ℂ, ‖z‖ < 1 →
      HasDerivAt F (((δ:ℂ) / (1 - z^2)) • complexField A B (F z)) z)
    (n : ℕ) : encode (seriesTerm M e δ x n) = discCoeff F n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [seriesTerm_zero, discCoeff_zero, hx]
    | succ n =>
      have hp : ∀ k ≤ n, encode (seriesTerm M e δ x k) = discCoeff F k :=
        fun k hk => ih k (Nat.lt_succ_of_le hk)
      funext i
      have he := congrArg (fun v => encode v i) (seriesTerm_rec M e δ x n)
      simp only [map_smul,map_add,Pi.add_apply,Pi.smul_apply,Complex.real_smul,
        Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast] at he
      rw [hp (n-1) (Nat.sub_le _ _)] at he
      have hb := disk_balance hd n i
      rw [sampleField_coefficient hr (disk_differentiable hd) hp i] at hb
      exact mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n : (n:ℂ)+1 ≠ 0) (he.trans hb.symm)

/-- No coefficient or tail bound needs to be supplied. This also shows that
the choice of complex multilinear witnesses cannot affect the answer. -/
theorem seriesTerm_eq
    (hr : ∀ v : Sphere, complexField A B (encode v) = encode (sphereField M e v))
    (hx : F 0 = encode x)
    (hd : ∀ z : ℂ, ‖z‖ < 1 →
      HasDerivAt F (((δ:ℂ) / (1 - z^2)) • complexField A B (F z)) z)
    (hs : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => z^n • a n) (F z))
    (n : ℕ) : encode (seriesTerm M e δ x n) = a n := by
  rw [seriesTerm_discCoeff hr hx hd n,discCoeff_unique (disk_differentiable hd) hs]

end ThreeBody.Space
