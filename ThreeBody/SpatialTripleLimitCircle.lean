module

public import ThreeBody.SpatialTripleLimitEscape

/-! # An interval of initially contracting equilateral triangles -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}

def α (x : ℝ) := (1-(x/16)^2)/(1+(x/16)^2)
def β (x : ℝ) := (2*(x/16))/(1+(x/16)^2)
def shot (x : ℝ) := speed (α x) (β x)

lemma circle (x : ℝ) : α x^2+β x^2=1 := by
  unfold α β
  field_simp
  ring

lemma horizontal : β x=0 ↔ x=0 := by
  rw [β,div_eq_zero_iff]
  simp [show 1+(x/16)^2≠0 by positivity]

lemma radial : shot 0=speed 1 0 := by simp [shot,α,β]

lemma interval (hx : |x|≤1/2) : 31/32<α x ∧ |β x|≤1/16 := by
  have hs : x^2≤1/4 := by nlinarith [sq_abs x,abs_nonneg x]
  have hp : 0<1+(x/16)^2 := by positivity
  constructor
  · rw [α,lt_div_iff₀ hp]
    linarith only [hs]
  rw [β,abs_div,abs_of_pos hp,le_div_iff₀ (by norm_num),div_mul_eq_mul_div,
    div_le_iff₀ hp]
  have hb : |2*(x/16)|=|x|/8 := by rw [abs_mul,abs_div];norm_num;ring
  rw [hb]
  linarith only [hx,sq_nonneg x]

def Shrinking (V : Triple3) : Prop :=
  ⟪here.2.1-here.1,V.2.1-V.1⟫ < -16 ∧
  ⟪here.2.2-here.2.1,V.2.2-V.2.1⟫ < -16 ∧
  ⟪here.2.2-here.1,V.2.2-V.1⟫ < -16

lemma shrinking (hx : |x|≤1/2) : Shrinking (shot x) := by
  obtain ⟨ha,hb⟩ := interval hx
  rw [abs_le] at hb
  simp only [Shrinking,shot,PiLp.inner_apply,Fin.sum_univ_three]
  norm_num [here,speed,mirror,Real.inner_apply]
  exact ⟨by linarith only [ha,hb],by linarith only [ha,hb],by linarith only [ha,hb]⟩

variable (hg : 0<G)

def Fixed (G : ℝ) (hg : 0<G) (V : Triple3) : Prop :=
  (masses G hg).center V=0 ∧ (∀ u v, (masses G hg).angular here V u v=0) ∧
  (masses G hg).energyOf here V=9-G/√2 ∧ Shrinking V

lemma fixed (hx : |x|≤1/2) : Fixed G hg (shot x) :=
  ⟨balance hg _ _,spin hg _ _,energy hg (circle _),shrinking hx⟩

end TripleLimit
end ThreeBody.Space
