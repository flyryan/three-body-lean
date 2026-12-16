module

public import ThreeBody.ReadingTransfer

/-! # Derivatives of the recorded quadratic polynomials -/
@[expose] public section
noncomputable section
namespace ThreeBody.Recovery.Stored

abbrev Assignment := Fin 78 → Fin 12 × Fin 12

def products (p : Assignment) (x : State) : Fin 78 → ℝ :=
  fun k => x (p k).1 * x (p k).2

def productChange (p : Assignment) (x : State) : State →L[ℝ] (Fin 78 → ℝ) :=
  ContinuousLinearMap.pi fun k =>
    x (p k).1 • ContinuousLinearMap.proj (p k).2 +
    x (p k).2 • ContinuousLinearMap.proj (p k).1

theorem products_derivative (p : Assignment) (x : State) :
    HasFDerivAt (products p) (productChange p x) x := by
  apply hasFDerivAt_pi.mpr
  intro k
  exact (hasFDerivAt_apply (𝕜:=ℝ) (p k).1 x).mul (hasFDerivAt_apply (𝕜:=ℝ) (p k).2 x)

theorem products_bound {r : ℝ} {x : State} (hx : x ∈ domain r) (p : Assignment)
    (v : State) (k : Fin 78) : |productChange p x v k| ≤ 2*r*‖v‖ := by
  have hr : ‖x‖ ≤ r := by simpa [domain,Metric.mem_closedBall] using hx
  have hb (i j : Fin 12) : |x i * v j| ≤ r * ‖v‖ := by
    rw [abs_mul,←Real.norm_eq_abs,←Real.norm_eq_abs]
    exact mul_le_mul ((norm_le_pi_norm x i).trans hr) (norm_le_pi_norm v j) (norm_nonneg _)
      ((norm_nonneg _).trans hr)
  change |x (p k).1 * v (p k).2 + x (p k).2 * v (p k).1| ≤ _
  exact (abs_add_le _ _).trans ((add_le_add (hb _ _) (hb _ _)).trans (le_of_eq (by ring)))

def transform {n : ℕ} (s : Rows) : (Fin n → ℝ) →L[ℝ] Report :=
  ContinuousLinearMap.pi fun j => ∑ k : Fin n, col s k j • ContinuousLinearMap.proj k

theorem transform_apply {n : ℕ} (s : Rows) (v : Fin n → ℝ) :
    transform s v = action s v := by
  ext j
  simp only [transform,ContinuousLinearMap.pi_apply,sum_apply,smul_apply,
    smul_eq_mul,ContinuousLinearMap.proj_apply,action]

/-- The constant part is arbitrary because the recovery tests compare
differences. The two coefficient matrices use the same denominator. -/
def response (d : Data) (p : Assignment) (c : Report) (x : State) : Report :=
  (scale:ℝ)⁻¹ • (c + action d.linear x + action d.quad (products p x))

def slope (d : Data) (p : Assignment) (x : State) : State →L[ℝ] Report :=
  (scale:ℝ)⁻¹ • (transform d.linear + (transform d.quad).comp (productChange p x))

set_option maxRecDepth 4500 in
theorem response_derivative (d : Data) (p : Assignment) (c : Report) (x : State) :
    HasFDerivAt (response d p c) (slope d p x) x := by
  have h := (((hasFDerivAt_const (𝕜:=ℝ) c x).add
    (transform d.linear).hasFDerivAt).add
    ((transform d.quad).hasFDerivAt.comp x (products_derivative p x))).const_smul (scale:ℝ)⁻¹
  rw [zero_add] at h
  have he : response d p c = (scale:ℝ)⁻¹ •
      ((fun _ : State => c) + (⇑(transform d.linear : State →L[ℝ] Report)) +
        ((transform d.quad) ∘ products p)) := by
    ext z j
    simp [response,transform_apply]
  rw [he]
  exact h

end ThreeBody.Recovery.Stored
