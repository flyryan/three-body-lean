module

public import Ephem.Rates
public import Ephem.Transport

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

variable {θ:ℝ→ℝ}

lemma phase (a:B.Arc f T t) (hx:ClockPath M f T t θ) (g:Rates M f T t A l h n σ) :
    |θ t-firstLift M f t+firstLift M f T-n*(t-T)| ≤ σ*(t-T) + B.tail (feeS B A) (f T):=by
  have ha:0≤A:=(state a).positive.le.trans (g.root t (right_mem_Icc.mpr a.time))
  have h₀:=(feeS_pos B ha).le
  have y:=displacement (m:=fun s=>θ s-firstLift M f s-n*(s-T))
    (g₀:=fun s=>B.tail (feeS B A) (f s)-σ*s) a.time (by
      intro s hs
      have b:=a.restrict hs
      obtain ⟨d,hd,hd'⟩:=Bounds.tail_rate (a.zone s hs) (a.velocity s hs) b.rapid.le h₀
      refine ⟨_,_,mean_slope a hx hs n,hd.sub ((hasDerivAt_id' s).const_mul σ),?_⟩
      rw [Real.norm_eq_abs]
      apply (abs_sub _ _).trans
      linarith only [hd',g.mean s hs,driftQ_bound b (g.root s hs)])
  rw [Real.norm_eq_abs,hx.start,sub_self,mul_zero] at y
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp y).1,(abs_le.mp y).2,B.cost_nonneg h₀ (f t)])

theorem mean_bound (a:B.Arc f T t) (hx:ClockPath M f T t θ) (g:Rates M f T t A l h n σ):
    |mean (firstLift M f T) (secondLift M f T) (θ t) - n*(t-T)| ≤
      σ*(t-T)+B.tail (2*feeS B A+feeC B) (f T):=by
  have y:=abs_le.mp (phase a hx g)
  have v:=abs_le.mp (trackS a hx g.root)
  have e:B.tail (2*feeS B A+feeC B) (f T)=B.tail (feeS B A) (f T) +
      B.tail (feeS B A+feeC B) (f T):=by unfold Bounds.tail;ring
  rw [mean,e,abs_le]
  constructor <;> linarith only [y.1,y.2,v.1,v.2]

/-- All orbital evolution between the two dates is encapsulated by
one real angle with two explicit scalar error bounds. -/
theorem report (a:B.Arc f T t) (g:Rates M f T t A l h n σ):
    ∃ u:ℝ,
      |mean (firstLift M f T) (secondLift M f T) u - n*(t-T)| ≤
        σ*(t-T)+B.tail (2*feeS B A+feeC B) (f T) ∧
      |secondLift M f t-cosine (firstLift M f T) (secondLift M f T) u| ≤
        B.tail (feeS B A+feeC B) (f T):=by
  obtain ⟨θ,hθ⟩:=lift a
  exact ⟨_,mean_bound a hθ g,trackC a hθ g.root⟩

end Ephem
