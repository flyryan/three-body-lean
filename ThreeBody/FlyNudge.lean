module

public import ThreeBody.FlyEnvelope
public import ThreeBody.EscapeNudge

/-! # Changing the inner angular momentum in an arbitrary open set at a late visit -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

structure Constraints (p : Phase) : Prop where
  defect_one : defect p = 1
  spin_zero : spin p = 0

def nudgeCost (B : ℝ) := (B+1) * (12*B)

structure Nudge (B δ : ℝ) (p q : Phase) : Prop where
  constraint : Constraints q
  outer_eq : outer q = outer p
  inner_eq : innerEnergy q = innerEnergy p
  change : δ ≤ momentum p - momentum q
  osc_le : √(osc p q) ≤ nudgeCost B * δ
  vel_le : ‖speed q-speed p‖ ≤ nudgeCost B * δ

lemma osc_le (hB : 1 ≤ B) (hδ : 0 < δ) (he : -B ≤ innerEnergy p)
    (hw : ‖rate q - rate p‖ ≤ 12*B*δ) (hu : ‖root q - root p‖ ≤ 12*B*δ) :
    √(osc p q) ≤ nudgeCost B * δ := by
  have hb := zero_lt_one.trans_le hB
  rw [Real.sqrt_le_iff,osc,nudgeCost,mul_assoc (B+1)]
  rw [norm_sub_rev,norm_sub_rev (root p),mul_pow (B+1)]
  refine ⟨by positivity,?_⟩
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have h₃ : B+1 ≤ (B+1)^2 := by nlinarith only [hB]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hb.le,
    mul_le_mul_of_nonneg_right he (sq_nonneg ‖root q-root p‖),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (12*B*δ))]

theorem change_inside (hB : 1 ≤ B) (hf : Constraints p) (hl : -B ≤ innerEnergy p)
    (hn : innerEnergy p ≤ 0) (hu : B * length p ≤ 1/8) (hy : 1 ≤ ‖outer p‖)
    {P : Phase → Prop} (hP : ∀ᶠ q in 𝓝 p, P q) :
    ∃ δ > 0, ∃ q, P q ∧ Nudge B δ p q := by
  obtain ⟨ε,hε,hq⟩ := Metric.eventually_nhds_iff.mp hP
  have hb := zero_lt_one.trans_le hB
  let δ := min (1/(32*B)) (ε/(24*B))
  have hδ : 0 < δ := by unfold δ; positivity
  have hr : 12*B*δ < ε := by
    have ht : δ ≤ ε/(24*B) := min_le_right _ _
    rw [le_div_iff₀ (by positivity : 0 < 24*B)] at ht
    linarith only [ht,hε]
  obtain ⟨U,W,V,h₁,h₂,h₃,_,h₄,h₅,h₆⟩ :=
    spin_step hB hl hn hu hy hf.defect_one hf.spin_zero hδ.le (min_le_left _ _)
  let q : Phase := (U,W,outer p,V,innerEnergy p)
  refine ⟨δ,hδ,q,hq ?_,⟨h₁,h₂⟩,rfl,rfl,h₃,osc_le hB hδ hl h₅ h₄,?_⟩
  · change dist (U,W,outer p,V,innerEnergy p)
      (root p,rate p,outer p,speed p,innerEnergy p) < ε
    simp only [Prod.dist_eq,max_lt_iff,dist_self]
    simp only [dist_eq_norm_sub]
    exact ⟨h₄.trans_lt hr,h₅.trans_lt hr,hε,h₆.trans_lt hr,hε⟩
  refine h₆.trans ?_
  rw [nudgeCost,mul_assoc (B+1)]
  exact le_mul_of_one_le_left (by positivity) (by linarith only [hB])

end ThreeBody.Release.Escape.Lift
