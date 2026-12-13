module

public import ThreeBody.SpatialEndpointTwins
public import ThreeBody.SpatialWindowExample

/-! # An exact test beyond the quadratic horizon -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.TestWindow
open Horizon.RadialTime

set_option maxHeartbeats 2000000 in
theorem data :
    let p := line.parameters valid
    p.size line.X = 2 ∧ p.relative line.X line.V = 0 ∧
    p.size line.V = 0 ∧ p.compareEnergy line.X line.V 4 0 = .eq ∧
    line.boundTest valid = some true := by
  dsimp only
  decide +kernel

noncomputable def endTime := π / (2*√2)

theorem values : line.boundTime valid = endTime ∧ line.radialPeriod valid = 2*endTime := by
  obtain ⟨hs,hr,hk,hc,_⟩ := data
  have he := ((line.parameters valid).ordinary_compare line.V 4 0 (line.distinct valid)).2.1.mp hc
  norm_num at he
  let M := (line.parameters valid).real
  let X := Search.realize line.X
  let V := Search.realize line.V
  have hg : M.energyOf X V = -2 := by
    change (line.parameters valid).real.energyOf (Exact.embed line.X) (Exact.embed line.V) = -2
    linarith only [he]
  have hI : M.spread X = 2 := by
    exact ((line.parameters valid).size_cast line.X).symm.trans (by rw [hs]; norm_num)
  have hK : M.spread V = 0 := by
    exact ((line.parameters valid).size_cast line.V).symm.trans (by rw [hk]; norm_num)
  have hR : M.relative X V = 0 := by
    exact ((line.parameters valid).relative_cast line.X line.V).symm.trans (by rw [hr]; norm_num)
  have hb : M.binding X = 2 := by
    rw [Masses.energyOf,hK] at hg
    linarith only [hg]
  rw [Problem.boundTime,Problem.radialPeriod,line.parameters_ok valid]
  change instant M X V = endTime ∧ period M X V = 2*endTime
  have h4 : √(-2 * (-2:ℝ)) = 2 := by rw [show -2 * (-2:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [instant,period,hI,hR,hb,hg,h4,duration_rest,endTime]
  constructor <;> field_simp <;> exact Real.sq_sqrt (by norm_num)

theorem times : 1.1107207345395915 < endTime ∧ endTime < 1.1107207345395916 := by
  have h : 0 < 2*√2 := by positivity
  have hn : 0 ≤ √2 := by positivity
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hu : √2 < 1.414213562373095049 := by nlinarith
  have hl : 1.414213562373095048 < √2 := by nlinarith
  rw [endTime,lt_div_iff₀ h,div_lt_iff₀ h]
  constructor
  · linarith only [hu,Real.pi_gt_d20]
  · linarith only [hl,Real.pi_lt_d20]

theorem longer {D : Set ℝ} {f : ℝ → Triple3} (H : line.Flight valid D f) :
    line.guaranteed valid 1 = false ∧ D = Ioo (-endTime) endTime ∧
      Icc (-1.11:ℝ) 1.11 ⊆ D := by
  have hd := line.boundTest_domain valid H data.2.2.2.2
  rw [values.1,values.2,show endTime - 2*endTime = -endTime by ring] at hd
  refine ⟨by rw [Problem.guaranteed,spin_zero,at_limit]; rfl,hd,?_⟩
  rw [hd]
  intro t ht
  constructor <;> linarith only [times.1,ht.1,ht.2]

end Enclosures.TestWindow

end ThreeBody.Space
