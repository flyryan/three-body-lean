module

public import Ephem.Circle

@[expose] public section
noncomputable section
namespace Ephem

open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
open Flyout (left right left_pos right_pos)

/-- Information about the desired distance r, given only the two launch
coordinates p,q, gravity k, a frequency target m and explicit costs. -/
structure Readout (k p q m σ ρ l h r:ℝ) : Prop where
  grav : 0<k
  ellipse : Disk p q
  size : 0≤r
  data : ∃ u z:ℝ,z∈Icc l h ∧ |mean p q u-m|≤σ ∧
    |z*r/k-radius p q u|≤ρ

theorem read (a:B.Arc f T t) (g:Rates M f T t A l h n γ)
    (hσ:γ*(t-T)+B.tail (2*feeS B A+feeC B) (f T) ≤ σ)
    (hρ:B.tail (feeS B A+feeC B) (f T) ≤ ρ):
    Readout (gm M) (firstLift M f T) (secondLift M f T) (n*(t-T)) σ ρ l h ‖pair (f t)‖:=by
  obtain ⟨u,hu,hv⟩:=report a g
  refine ⟨gm_pos M,disk (a.restrict (left_mem_Icc.mpr a.time)),norm_nonneg _,
    u,_,g.size,hu.trans hσ,?_⟩
  rw [show energyRoot M f t^2 * ‖pair (f t)‖/gm M-radius (firstLift M f T)
      (secondLift M f T) u = -(secondLift M f t-cosine (firstLift M f T) (secondLift M f T) u) by
        unfold secondLift eccC radius energyRoot innerPos innerVel
        ring,abs_neg]
  exact hv.trans hρ

lemma radial_cover (hk:0<k) (hr:0≤r) (hz:w∈Icc l h)
    (hρ:|w*r/k-u|≤ρ) : k*(u-ρ)≤h*r ∧ l*r≤k*(u+ρ):=by
  have ha:=(abs_le.mp hρ)
  have hy:=((le_div_iff₀ hk).1 (show u-ρ≤w*r/k by linarith only [ha.1]))
  have hx:=((div_le_iff₀ hk).1 (show w*r/k≤u+ρ by linarith only [ha.2]))
  constructor <;> linarith only [hx,hy,mul_le_mul_of_nonneg_right hz.1 hr,
    mul_le_mul_of_nonneg_right hz.2 hr]

theorem Readout.bracket (g:Readout k p q m σ ρ l h r)
    (hu:mean p q a < m-σ) (hv:m+σ < mean p q b)
    (hx:∀ w∈Icc a b,u≤radius p q w ∧ radius p q w≤v):
    k*(u-ρ)≤h*r ∧ l*r≤k*(v+ρ):=by
  obtain ⟨w,z,hz,hw,hd⟩:=g.data
  have t:w∈Icc a b:=by
    have ht:=abs_le.mp hw
    constructor
    · by_contra! h
      linarith only [hu,ht.1,g.ellipse.monotone h.le]
    · by_contra! h
      linarith only [hv,ht.2,g.ellipse.monotone h.le]
  obtain ⟨h₁,h₂⟩:=radial_cover g.grav g.size hz hd
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (hx w t).1 _) g.grav.le) h₁,
    h₂.trans (mul_le_mul_of_nonneg_left (add_le_add_left (hx w t).2 _) g.grav.le)⟩

end Ephem
