module

public import Ferry.Shear

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
lemma fit_arg (X Y Z P Q : V ℝ) (k : ℝ) :
    fit X Y (k • Z) P Q = k • fit X Y Z P Q := by
  simp only [fit,map_smul,dotProduct_smul,smul_eq_mul,mul_smul,←smul_sub]
  rw [smul_comm]

lemma result (X A Y C Z : V ℝ) (k a c : ℝ) :
    output X A Y C Z (k • Z) a c =
      (a*(c+3*k^2)) • (Z ⨯₃ fit X Y Z A C) := by
  simp only [output,fit_arg,map_smul,map_neg,LinearMap.smul_apply]
  ext i
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
  ring

variable (s : Case q x₀ x₁ x₂ a₀ a₁ a₂ z w g f X A Y C c)
include s

lemma Case.axis {l : Ultrafilter ℝ} (o : ↑l ≤ (atTop : Filter ℝ))
    (hz : Tendsto (ray z (radius z)) (↑l) (𝓝 Z)) :
    Z ⨯₃ fit X Y Z A C=0 := by
  obtain ⟨U,hw⟩:=s.duo.runner.limit o
  have h:=tendsto_nhds_unique (s.asymptotic o hz hw)
    ((zero_impulse s.duo s.law s.raw).mono_left o)
  rw [coasting o s.duo s.law hz hw,←sub_smul,result] at h
  have k:=s.duo.mass
  exact (smul_eq_zero.mp h).resolve_left
    (mul_pos (lead_pos k) (by positivity)).ne'

lemma Case.align (hz : Tendsto (ray z (radius z)) atTop (𝓝 Z)) :
    (X ⨯₃ Y) ⬝ᵥ Z=0 ∧ Z ⨯₃ fit X Y Z A C=0 :=
  ⟨s.annihilates (le_refl _) hz, s.axis (Ultrafilter.of_le atTop)
    (hz.mono_left (Ultrafilter.of_le _))⟩

end Ferry
