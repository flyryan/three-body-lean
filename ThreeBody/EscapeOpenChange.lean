module

public import ThreeBody.EscapeOpenShear

/-! # Small shears stay on the prescribed physical surface after rescaling -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {E ε a b k d r : ℝ} {p z : Lift.Phase}

namespace ShapePatch
variable {P : Start} {x u y v c : ℂ} {s : Space3}

lemma ordinary_open {Q : Bodies ℂ} (ho : Sundman.ordinary Q) :
    ∀ᶠ P in 𝓝 Q, Sundman.ordinary P := by
  have h₁ : Continuous (fun P : Bodies ℂ => ‖P.2.1-P.1‖) := by fun_prop
  have h₂ : Continuous (fun P : Bodies ℂ => ‖P.2.2-P.2.1‖) := by fun_prop
  have h₃ : Continuous (fun P : Bodies ℂ => ‖P.2.2-P.1‖) := by fun_prop
  simp only [Sundman.ordinary,Gaps.regular,gap_sum] at ho ⊢
  exact ((h₁.tendsto Q).eventually (lt_mem_nhds ho.1)).and
    (((h₂.tendsto Q).eventually (lt_mem_nhds ho.2.1)).and
     ((h₃.tendsto Q).eventually (lt_mem_nhds ho.2.2)))

lemma energy_cont (M : Masses) (ho : Sundman.ordinary P.1) :
    ContinuousAt (fun Q : Start => M.energyOf Q.1 Q.2) P := by
  simp only [Sundman.ordinary,Gaps.regular,gap_sum] at ho
  unfold Masses.energyOf Masses.spread Masses.relative Masses.binding
  fun_prop (disch := first | exact ho.1.ne' | exact ho.2.1.ne' | exact ho.2.2.ne' | norm_num)

lemma family_cont (P : Start) {f g : ℂ → ℝ} (hf : ContinuousAt f c) (hg : ContinuousAt g c) :
    ContinuousAt (fun z => family P (f z) (g z) z) c := by
  unfold family moved corrected assemble
  fun_prop

lemma factor_cont (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁)
    (hp : P ∈ surface M E) : ContinuousAt (factor M E P) 0 := by
  have ho : Sundman.ordinary (family P 1 1 0).1 := by rw [restore_one h₂ h₃ hp]; exact hp.1
  have hf : ContinuousAt (family P 1 1) 0 :=
    family_cont P (f := fun _ => 1) (g := fun _ => 1) continuousAt_const continuousAt_const
  exact ((energy_cont M ho).comp hf).div_const E

lemma vary_near (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁)
    (hE : E < 0) (hp : P ∈ surface M E) :
    Tendsto (vary M E P) (𝓝 0) (𝓝 P) ∧
      ∀ᶠ c in 𝓝 (0:ℂ), 0 < factor M E P c ∧ vary M E P c ∈ surface M E := by
  have hf := factor_cont h₂ h₃ hp
  have h₀ : 0 < factor M E P 0 := zero_lt_one.trans_eq (factor_zero h₂ h₃ hE hp).symm
  have hc : ContinuousAt (vary M E P) 0 :=
    family_cont P hf (hf.inv₀ h₀.ne').sqrt
  rw [ContinuousAt,vary_zero h₂ h₃ hE hp] at hc
  refine ⟨hc,?_⟩
  filter_upwards [hf.tendsto.eventually (lt_mem_nhds h₀),hc.fst_nhds.eventually
    (ordinary_open hp.1)] with c ha ho
  exact ⟨ha,ho,centered h₂ h₃ _ _ _,centered h₂ h₃ _ _ _,vary_energy h₂ h₃ ha,
    angular h₂ h₃ hp _ _ _⟩

lemma vary_shape (ho : Sundman.ordinary P.1) (ha : 0 < factor M E P c) :
    bodyShape (vary M E P c).1 = shape 1 (ratio (bodyShape P.1)+c) := by
  have hx := norm_pos_iff.mp ho.1
  rw [vary,family,assembled_shape ha,bodyShape,of_jacobi hx,normalize_shape hx,moved,
    add_div,mul_div_cancel_right₀ _ hx]

end ShapePatch

end ThreeBody.Release.Escape
