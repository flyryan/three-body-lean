module

public import RayEnergy

/-! A joint forecast. The slope is quantified *before* the observation
date. The interval for it, not the slope itself, is launch data. -/
@[expose] public noncomputable section
namespace Ephem
open Set Filter Real
open scoped Topology
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Burrau
open ThreeBody.Space.Tidal.Scattering ThreeBody.Release
variable {M : Masses} {Q V : Triple3} {f : ℝ → Triple3} {D : Set ℝ}
  {B : Bounds M} {U J A l h n γ s t T ν : ℝ} {θ : ℝ → ℝ}

def phaseFee (B : Bounds M) (A J : ℝ) := clockFee M A J + 2*feeS B A + feeC B

lemma tail_between {F : ℝ → ℝ} {c : ℝ} (a : B.Arc f T t)
    (i : s ∈ Icc T t) (p : 0 ≤ c)
    (d : ∀ r ∈ Icc T t, ∃ u, HasDerivAt F u r ∧ |u| ≤ c/B.gap (f r)^3) :
    |F t-F s| ≤ B.tail c (f s) := by
  rw [← Real.norm_eq_abs]
  refine le_trans ?_ (sub_le_self _ (B.cost_nonneg p (f t)))
  apply displacement (g₀:=fun r => B.tail c (f r)) i.2
  intro r hr
  have j : r ∈ Icc T t := ⟨i.1.trans hr.1,hr.2⟩
  obtain ⟨u,hu,x⟩ := d r j
  obtain ⟨v,hv,y⟩ := Bounds.tail_rate (a.zone r j) (a.velocity r j) (a.restrict j).rapid.le p
  exact ⟨u,v,hu,hv,by rw [Real.norm_eq_abs]; exact x.trans y⟩

lemma mean_between (a : B.Arc f T t) (w : ClockPath M f T t θ) (i : s ∈ Icc T t)
    (r : Rates M f T t A l h n γ) (p : 0 < J)
    (hν : ∀ s ≥ T, |Scattering.clock M f s-ν| ≤ clockFee M A J/B.gap (f s)^3) :
    |θ t-firstLift M f t-ν*(t-T)-(θ s-firstLift M f s-ν*(s-T))| ≤
      B.tail (clockFee M A J + feeS B A) (f s) := by
  have ha := (state a).positive.trans_le (r.root t (right_mem_Icc.mpr a.time))
  have hn : 0 ≤ clockFee M A J + feeS B A :=
    (add_pos (div_pos (by positivity) (gm_pos M)) (feeS_pos B ha.le)).le
  apply tail_between (F:=fun s => θ s-firstLift M f s-ν*(s-T)) a i hn
  intro u hu
  refine ⟨_,mean_slope a w hu ν,?_⟩
  rw [add_div]
  exact (abs_sub _ _).trans (add_le_add (hν u hu.1)
    (driftQ_bound (a.restrict hu) (r.root u hu)))

lemma uniform_mean (a : B.Arc f T t) (w : ClockPath M f T t θ)
    (r : Rates M f T t A l h n γ) (p : 0 < J)
    (hν : ∀ s ≥ T, |Scattering.clock M f s-ν| ≤ clockFee M A J/B.gap (f s)^3) :
    |mean (firstLift M f T) (secondLift M f T) (θ t)-ν*(t-T)| ≤
      B.tail (phaseFee B A J) (f T) := by
  have v := mean_between a w (left_mem_Icc.mpr a.time) r p hν
  rw [w.start,sub_self,mul_zero] at v
  have z := abs_le.mp (trackS a w r.root)
  have e : B.tail (phaseFee B A J) (f T) =
      B.tail (clockFee M A J + feeS B A) (f T) + B.tail (feeS B A + feeC B) (f T) := by
    unfold phaseFee Bounds.tail
    ring
  rw [mean,e,abs_le]
  constructor <;> linarith only [(abs_le.mp v).1,(abs_le.mp v).2,z.1,z.2]

theorem Settings.joint (g : Settings B (f T) (deriv f T) U J l h A n γ)
    (H : MaximalFlight M Q V D f) (hT : T ∈ D) :
    ∃ ν > 0, |ν-n| ≤ γ ∧ Tendsto (Scattering.clock M f) atTop (𝓝 ν) ∧
      ∀ t ≥ T, t ∈ D ∧
        Readout (gm M) (firstLift M f T) (secondLift M f T) (ν*(t-T))
          (B.tail (phaseFee B A J) (f T)) (B.tail (feeS B A + feeC B) (f T))
          l h ‖pair (f t)‖ := by
  obtain ⟨ν,hν,b,c,d⟩ := g.common H hT
  refine ⟨ν,hν,b,c,?_⟩
  intro t ht
  have a := extend H hT g.initial ht
  have r := calibrated a g.price g.low g.high g.peak g.bound g.forward g.slow g.fast
  obtain ⟨θ,w⟩ := lift a
  refine ⟨g.initial.forever hT H ht,gm_pos M,disk (a.restrict (left_mem_Icc.mpr ht)),
    norm_nonneg _,θ t,_,r.size,uniform_mean a w r g.price.reserve d,?_⟩
  rw [show energyRoot M f t^2 * ‖pair (f t)‖/gm M-radius (firstLift M f T)
      (secondLift M f T) (θ t) = -(secondLift M f t-cosine (firstLift M f T)
        (secondLift M f T) (θ t)) by
      unfold secondLift eccC radius energyRoot innerPos innerVel
      ring,abs_neg]
  exact trackC a w r.root

end Ephem
