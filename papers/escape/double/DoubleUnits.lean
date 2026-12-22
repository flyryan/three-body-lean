import DoubleTransfer

/-! Entry is at absolute time 4/r. The physical intercept absorbs
log r and keeps the launch, rather than the entry date, at zero. -/
namespace Three.DoubleUnits
noncomputable section
open RealPhase TailChart TailFlight ExitPlane ExitInput DoubleClock DoubleCode
open Outward.Example Filter Topology
variable {v b : Point} {u : Params → Track} {H : Track} {r s T : ℝ}

def physical (v b : Point) (r : ℝ) := r⁻¹ • b - Real.log r • PathForce.A m v

lemma intercept (v b : Point) (e : 0<r) :
    offset m v (r*Real.log r)+r • physical v b r=b := by
  rw [offset,physical,smul_sub,smul_inv_smul₀ e.ne',smul_smul,add_sub_cancel]

lemma transverse (e : 0<r) (n : ExitTransverse.cut v b≠0) :
    ExitTransverse.cut v (physical v b r)≠0 := by
  rw [physical,map_sub,map_smul,map_smul,ExitTransverse.force,smul_zero,sub_zero]
  exact smul_ne_zero (inv_ne_zero e.ne') n

lemma restore (e : 0<r) (a : 0<T) :
    address 1 (r*Real.log r) (r*T) r = address 1 0 T 1 := by
  simp only [address,Real.log_mul e.ne' a.ne',Prod.mk.injEq]
  constructor <;> field_simp
  ring

theorem read (e : 0<r) (k : r*s=4) (p : Sol m r v b H)
    (a : TailChart.Branch m v 0 u) :
    ∀ᶠ T in atTop, run m r v b H 1 r⁻¹ 1 (T-s) =
      ExitClock.chart m 1 v (physical v b r) u 1 (address 1 0 T 1) := by
  have y := tendsto_id.const_mul_atTop e
  have l := (spot_limit.comp (ExitInput.shift.comp y)).eventually (p.agree a)
  filter_upwards [l,y.eventually (eventually_gt_atTop 4),eventually_gt_atTop (0:ℝ)]
    with T j z w
  have h := ExitClock.read (t:=r) (δ:=r*Real.log r) (m:=m) (v:=v) (b:=physical v b r)
    (h:=u) (H:=H) one_ne_zero (show 4<r*T from z)
    (by rw [intercept v b e,one_mul];exact p)
    (by rw [intercept v b e,one_mul];exact j) 1
  rw [intercept v b e,one_mul,one_smul,restore e w] at h
  simpa only [run,TailFlight.factor,one_mul,one_div,inv_inv,one_smul,mul_sub,k] using h

theorem both {z : ℝ → State} (e : 0<r) (k : r*s=4) (p : Sol m r v b H)
    (a : TailChart.Branch m v 0 u)
    (match_run : ∀ t:ℝ,0≤t→z (t+s)=run m r v b H 1 r⁻¹ 1 t) :
    ∀ᶠ t in atTop, (fun d => z (rate d*Real.exp t)) =
      DoubleShear.view v (physical v b r) u (LogShear.sample t 0) := by
  have j : ∀ᶠ T in atTop,z T=ExitClock.chart m 1 v (physical v b r) u 1 (address 1 0 T 1) := by
    filter_upwards [read e k p a,eventually_ge_atTop s] with T g i
    simpa only [sub_add_cancel] using (match_run _ (sub_nonneg.mpr i)).trans g
  filter_upwards [eventually_all.mpr (fun d =>
    ((DoubleAlong.late d).comp Real.tendsto_exp_atTop).eventually j)] with t y
  funext d
  rw [DoubleShear.view,←ExitInput.ordinary 1,DoubleShear.at_address d (Real.exp_pos t)]
  exact y d

end
end Three.DoubleUnits
