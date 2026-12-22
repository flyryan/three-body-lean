import ExitNormalFlow

/-! The original launch is planar exactly when its chart data admit the same reflection. -/
namespace Three.ExitNormal
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve RealPhase.Data RealPhase.Data.Restriction ExitMirror Set 
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track} {I : Set ℝ} {z : ℝ → State} {d : ℝ} {x : State} {r : Snapshot}


theorem launch (p : Sol m g v b H) (a : Scales m g d 1) (j : n≠0) :
    lies n (run m g v b H 1 d 1 0) ↔ ExitMirror.turn n v=v ∧ ExitMirror.turn n b=b := by
  have k := TailFlight.ordinary p a (one_pow 2)
  have o : (0:ℝ)∈times 1 d 1 := by norm_num [times]
  have f : ∀ᶠ t in atTop, d*t ∈ times 1 d 1 ∧
      (lies n (run m g v b H 1 d 1 (d*t)) ↔
        ExitMirror.turn n (pos m g v b H t)=pos m g v b H t ∧
        ExitMirror.turn n (TailFlight.vel m g v H t)=TailFlight.vel m g v H t) := by
    filter_upwards [eventually_gt_atTop (-3:ℝ)] with t h
    have r := a.distance.ne'
    have y : TailFlight.factor 1 d 1 * (d*t)=t := by rw [TailFlight.factor];field_simp
    refine ⟨by change -3 < TailFlight.factor 1 d 1 * (d*t);rwa [y],?_⟩
    simp only [lies,run,y,map_smul,one_mul,one_smul]
    exact and_congr ((smul_right_injective Point r).eq_iff) Iff.rfl
  rw [← ExitBearing.criterion p]
  constructor
  · intro u
    exact f.mono fun _ w=>w.2.mp (propagate k o w.1 j u)
  · intro u
    obtain ⟨t,⟨r,l⟩,w⟩:=(f.and u).exists
    exact propagate k r o j (l.mpr w)

theorem classified (p : Sol m g v b H) (a : Scales m g d 1) (h : pole v≠0) :
    (∃ n : V ℝ,n≠0 ∧ lies n (run m g v b H 1 d 1 0)) ↔
      ExitMirror.turn (pole v) b=b := by
  constructor
  · rintro ⟨n,j,w⟩
    obtain ⟨e,f⟩ := (launch p a j).mp w
    exact unique j e f
  · exact fun w=>⟨_,h,(launch p a h).mpr ⟨fixed v,w⟩⟩

end
end Three.ExitNormal
