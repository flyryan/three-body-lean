module

public import ThreeBody.SpaceFlyoutPythagorean
public import ThreeBody.SpatialTidalEscape

/-! # Specific binary energy and torque reserves at the second exit -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton.Pythagoras
open Search Radix

variable {F : ℝ → Triple3} {D : Set ℝ} {Q V : Triple3}

open ThreeBody.Space.Burrau

variable {x y u w : E}

/-- The extra precision here is for the separate energy-and-spin test. -/
lemma Position.tighter (h : Position x y) : ‖x‖ ≤ 63/5 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [norm3]
  have h₀ : |x 0| ≤ 231/100 := abs_le.mpr ⟨by linarith [h.x0.1], by linarith [h.x0.2]⟩
  have h₁ : |x 1| ≤ 1235/100 := abs_le.mpr ⟨by linarith [h.x1.1], by linarith [h.x1.2]⟩
  have a := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr h₀
  have b := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr h₁
  have c := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr h.x2
  rw [sq_abs] at a b c
  linarith only [a,b,c]

lemma inner_speed (hv : ‖V-realize finalBox.v‖ ≤ (1/10000:ℚ)) :
    ‖pair V‖^2 ≤ 1/2 := by
  have h0 := (coordinate hv 0).1
  change |pair V 0 - (((-51560/100000:ℚ):ℝ) - ((-77634/100000:ℚ):ℝ))| ≤
    2* (((1/10000:ℚ)):ℝ) at h0
  have h2 := (coordinate hv 2).1
  change |pair V 2 - (((0:ℚ):ℝ) - ((0:ℚ):ℝ))| ≤ 2*(((1/10000:ℚ)):ℝ) at h2
  norm_num [abs_le] at h0 h2
  have h1 := (v_bounds hv).u1
  have a : |pair V 0| ≤ 3/10 := by rw [abs_le]; constructor <;> linarith only [h0.1,h0.2]
  have b : |pair V 1| ≤ 6/10 := by rw [abs_le]; constructor <;> linarith only [h1.1,h1.2]
  have c : |pair V 2| ≤ 1/100 := by rw [abs_le]; constructor <;> linarith only [h2.1,h2.2]
  rw [norm3]
  have ha := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr a
  have hb := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr b
  have hc := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr c
  rw [sq_abs] at ha hb hc
  linarith only [ha,hb,hc]

/-- The original choice w=1 works without optimizing the mass fractions. -/
def alternative : Tidal.Bounds system := ⟨14,1,23/6,1,by norm_num,
  by norm_num [Flyout.left,system],by norm_num [Flyout.right,system],by norm_num,by norm_num⟩

lemma alternative_gap (h : Position (pair Q) (Flyout.offset system Q)) :
    43 ≤ alternative.gap Q := by
  change (43:ℝ) ≤ ‖Flyout.offset system Q‖ - 1*14
  linarith only [h.outer_size.1]

lemma alternative_energy (h : Position (pair Q) (Flyout.offset system Q))
    (hv : ‖V-realize finalBox.v‖ ≤ (1/10000:ℚ)) :
    Tidal.specific system Q V ≤ -25/2 := by
  have hk := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 162) h.pair_size.1 h.tighter
  rw [Tidal.specific,show Tidal.gm system = 162 by norm_num [Tidal.gm,system]]
  linarith only [inner_speed hv,hk]

lemma alternative_cap : alternative.cap ≤ 34 := by
  rw [Tidal.Bounds.cap]
  apply Real.sqrt_le_iff.mpr
  norm_num [Tidal.gm,system,alternative]

lemma alternative_losses (hd : 43 ≤ alternative.gap Q) :
    alternative.tail alternative.work Q ≤ 1/5 ∧
    alternative.tail alternative.torque Q ≤ 3/4 := by
  have hu := pow_le_pow_left₀ (by norm_num) hd 2
  have hc := alternative_cap
  have hp : 0 < alternative.gap Q := by linarith
  have hv : 0 < alternative.v := alternative.pace
  constructor
  · rw [Tidal.Bounds.tail,div_le_iff₀ (by positivity)]
    change 2*(1*36)*alternative.cap ≤ 1/5*(2*(23/6)*alternative.gap Q^2)
    linarith only [hu,hc]
  rw [Tidal.Bounds.tail,div_le_iff₀ (by positivity)]
  change 3/2*(1*36)*14^2 ≤ 3/4*(2*(23/6)*alternative.gap Q^2)
  linarith only [hu]

end Newton.Pythagoras

end ThreeBody.Space
