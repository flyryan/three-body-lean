module

public import ThreeBody.FlyReference

/-! # Seven free coordinates impose the inner energy constraint and zero spin -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

open Complex (I)

def incline (c : Coordinates) : ℝ :=
  (c.1.im * c.2.1 - 2/3 * area c.2.2.1 c.2.2.2) / c.1.re
def startRate (c : Coordinates) : ℂ := ⟨c.2.1,incline c⟩
def initial (c : Coordinates) : Phase :=
  (c.1,startRate c,c.2.2.1,c.2.2.2,(‖startRate c‖^2 - 1) / ‖c.1‖^2)

def tilt (t : ℝ) : Coordinates := (1,0,⟨t,t⟩,(77/20:ℝ) • I)

lemma project_initial (c : Coordinates) : project (initial c) = c := rfl

lemma initial_spin {c : Coordinates} (hr : 0 < c.1.re) : spin (initial c) = 0 := by
  simp only [spin,area,initial,root,rate,outer,speed,startRate,incline]
  field_simp
  ring

lemma initial_defect {c : Coordinates} (hr : 0 < c.1.re) : defect (initial c) = 1 := by
  have hn : c.1 ≠ 0 := fun h => hr.ne' (by rw [h]; rfl)
  simp only [defect,initial,rate,root,length,innerEnergy]
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))]
  ring

lemma tilt_zero : initial (tilt 0) = seed := by
  have hu : (⟨0,0⟩:ℂ) = 0 := rfl
  norm_num [seed,initial,tilt,axial,startRate,incline,area,hu]

lemma tilt_cont : Continuous tilt := by
  have he : ∀ t : ℝ, (⟨t,t⟩:ℂ) = t + (t:ℂ)*I := fun t => by apply Complex.ext <;> simp
  unfold tilt
  simp_rw [he]
  fun_prop

lemma chart_cont {c : Coordinates} (hr : 0 < c.1.re) : ContinuousAt initial c := by
  have hn : c.1 ≠ 0 := fun h => hr.ne' (by rw [h]; rfl)
  have hx : ContinuousAt startRate c := by
    have he (d : Coordinates) : startRate d = d.2.1 + (incline d:ℂ) * I := by
      apply Complex.ext <;> simp [startRate]
    simp_rw [funext he]
    unfold incline area
    fun_prop (disch := exact hr.ne')
  unfold initial
  fun_prop (disch := exact pow_ne_zero _ (norm_ne_zero_iff.mpr hn))

lemma seed_metrics : energy seed = -71/1200 ∧
    ‖minus seed‖ < length seed ∧ ‖plus seed‖ < length seed := by
  norm_num [seed,energy,axial,innerEnergy,speed,minus,plus,outer,base,length,root,norm_smul]

lemma mirror_energy (p : Phase) : energy (mirror p) = energy p := by
  rw [energy,(mirror_sides _).1,(mirror_sides _).2,norm_neg,norm_neg]
  change innerEnergy p + ‖speed p‖^2/3 - _ - _ = _
  unfold energy
  ring

lemma mirror_defect (p : Phase) : defect (mirror p) = defect p := by
  simp [defect,mirror,innerEnergy,length,root,rate]

end ThreeBody.Release.Escape.Lift
