module

public import Ephem.Holder
public import Ephem.Readout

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

/-- A single angle evaluation, including its residual, suffices. In the
cube-root test δ is an admissible error in dimensionless separation. -/
theorem Readout.predict (g:Readout k p q m σ ρ l h r)
    (u δ:ℝ) (hδ:9/2*(σ+|mean p q u-m|)^2≤δ^3):
    k*(radius p q u-δ-ρ)≤h*r ∧ l*r≤k*(radius p q u+δ+ρ) :=by
  obtain ⟨w,z,hz,hw,hd⟩:=g.data
  have e: |mean p q w-mean p q u|≤σ+|mean p q u-m|:=by
    rw [abs_sub_comm (mean p q u) m]
    exact (abs_sub_le _ m _).trans (add_le_add_left hw _)
  have hck: |radius p q w-radius p q u|≤δ:=by
    apply (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.le_iff_le.mp
    apply (g.ellipse.holder u w).trans
    apply le_trans _ hδ
    exact mul_le_mul_of_nonneg_left (by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) e 2) (by norm_num)
  have he:|z*r/k-radius p q u|≤ρ+δ:=
    (abs_sub_le _ (radius p q w) _).trans (add_le_add hd hck)
  have c:=radial_cover g.grav g.size hz he
  constructor <;> linarith only [c.1,c.2]

structure Settings (B:Bounds M) (P Z:Triple3) (U J l h A n σ:ℝ): Prop where
  initial : B.Check P Z
  price : Cost B P Z U J
  low : l≤ -2*corrected M P Z-2*(J/B.gap P^3)
  high : -2*corrected M P Z+2*(J/B.gap P^3)≤h
  peak : 0≤A
  bound : h≤A^2
  forward : 0≤n+σ
  slow : ((n-σ)*gm M)^2≤l^3
  fast : h^3≤((n+σ)*gm M)^2

variable {J:ℝ}

theorem Settings.observe (g:Settings B (f T) (deriv f T) U J l h A n γ)
    (H:MaximalFlight M Q V D f) (hT:T∈D) (h₀:T≤t)
    (hσ:γ*(t-T)+B.tail (2*feeS B A+feeC B) (f T) ≤ σ)
    (hρ:B.tail (feeS B A+feeC B) (f T) ≤ ρ):
    t∈D ∧ Readout (gm M) (firstLift M f T) (secondLift M f T) (n*(t-T)) σ ρ l h ‖pair (f t)‖:=by
  have a:=extend H hT g.initial h₀
  have w:=calibrated a g.price g.low g.high g.peak g.bound g.forward g.slow g.fast
  exact ⟨g.initial.forever hT H h₀,read a w hσ hρ⟩

end Ephem
