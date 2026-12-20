module

public import Bravo.Pivot

@[expose] public section
noncomputable section
namespace Bravo
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Ephem
open Newton.Pythagoras
open Search (realize point)
open Flyout (left right left_pos right_pos)
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
/-- Keep the exact cosine at a broad angular boundary instead of losing
quadratic information when the interval is more than half a radian. -/
theorem arc (g:Readout k p q m σ ρ l h r)
    (hs:|sine p q u|≤a) (hc:cosine p q u≤c)
    (hd:0≤sin d) (hp:d≤π) (hx:|m-(u+p)|+σ+a < d-c*sin d)
    (bound:∀ b:ℝ,cos d ≤ b → b ≤ 1 →
      v ≤ b*cosine p q u ∧ b*cosine p q u≤w):
    k*(1-w-a-ρ)≤h*r ∧ l*r≤k*(1-v+a+ρ):=by
  have z:=abs_le.mp (le_refl |m-(u+p)|)
  have j:=mean_plus hs hc hd
  apply g.bracket (a:=u-d) (b:=u+d)
  · linarith only [hx,z.1,j.2]
  · linarith only [hx,z.2,j.1]
  intro y hy
  have ht: |y-u| ≤ d := abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have t:=cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hp ht
  rw [Real.cos_abs] at t
  have k₁:=bound _ t (cos_le_one _)
  have k₂:=abs_le.mp (show |sin (y-u)*sine p q u|≤a by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans hs)
  have k₃:=cosine_add p q u (y-u)
  rw [show u+(y-u)=y by ring] at k₃
  unfold Ephem.radius
  constructor <;> linarith only [k₁.1,k₁.2,k₂.1,k₂.2,k₃]

lemma arc_pos {d a:ℝ} (ha:0≤a) (hi:a≤1) (hd:d≤π/2-a) (h:0≤d) :
    a-a^3/6-a^5/100≤cos d:=by
  have n:=abs_le.mp (Real.sin_bound (show |a|≤1 by simpa [abs_of_nonneg ha] using hi))
  rw [abs_of_nonneg ha] at n
  have e:=cos_le_cos_of_nonneg_of_le_pi h (show π/2-a ≤ π by linarith [pi_pos]) hd
  rw [Real.cos_pi_div_two_sub] at e
  linarith only [n.1,e]

lemma arc_neg (h:π/2≤d): -(d-π/2)≤cos d:=by
  have j: |sin (d-π/2)|≤ |d-π/2|:=abs_sin_le_abs
  rw [sin_sub_pi_div_two,abs_of_nonneg (sub_nonneg.mpr h)] at j
  linarith only [(abs_le.mp j).2]

end Bravo
