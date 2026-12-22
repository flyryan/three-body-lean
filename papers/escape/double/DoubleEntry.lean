import DoubleUnits

/-! Use the open entry theorem before forgetting the scale. Uniqueness
of the terminal velocity identifies the triangle in the six-root test. -/
namespace Three.DoubleEntry
noncomputable section
open RealPhase TailChart TailFlight ExitPlane ExitEntry DoubleClock DoubleUnits
open Outward.Example Filter Topology Set
variable {a b : Point} {I : Set ℝ} {p w : ℝ → Triple} {z : ℝ → State}

lemma enter (c : m.Motion I z) (ray : Ici 0 ⊆ I)
    (l : Tendsto (fun t => (z t).2) atTop (𝓝 a)) (h : Scalene a) :
    ∃ s ∈ I, ∃ r b H, 0<r ∧ r*s=4 ∧ Scales m r r⁻¹ 1 ∧ Sol m r a b H ∧
      run m r a b H 1 r⁻¹ 1 0=z s ∧
      ∀ t:ℝ,0≤t→z (t+s)=run m r a b H 1 r⁻¹ 1 t := by
  have y := normalize_limit m (Outward.slope c ray l) l
  obtain ⟨s,k,x,b,H,_,u,j⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and (y.eventually (open_entry m h))).exists
  let r := 4*s⁻¹
  have e : 0<r := by unfold r; positivity
  have f : r*s=4 := by rw [show r=4*s⁻¹ from rfl,mul_assoc,inv_mul_cancel₀ k.ne',mul_one]
  have g : m.G*r=r := one_mul _
  change Sol m (m.G*r) x b H at u
  change TailPair.entry m (m.G*r) x b H 1=(r • (z s).1,(z s).2) at j
  rw [g] at u j
  have d : Scales m r r⁻¹ 1 :=
    ⟨inv_pos.mpr e,one_pos,by rw [mul_inv_cancel₀ e.ne',one_pow,mul_one];rfl⟩
  have start : run m r x b H 1 r⁻¹ 1 0=z s := by
    rw [TailPair.initial,j,TailPair.stretch]
    simp [inv_smul_smul₀ e.ne']
  have cont := ExitMotion.continue_ray c (fun t ht => ray (add_nonneg ht k.le))
    (TailFlight.ordinary u d (one_pow _))
    (fun t ht => by simpa only [one_mul] using d.ray (one_pow _) t ht) start.symm
  have lim : Tendsto (fun t => (run m r x b H 1 r⁻¹ 1 t).2) atTop (𝓝 x) := by
    simpa only [one_mul,one_smul] using TailFlight.velocity x b H d (one_pow _)
  have eq : x=a := by
    apply tendsto_nhds_unique lim
    apply (l.comp (tendsto_atTop_add_const_right atTop s tendsto_id)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using congrArg Prod.snd (cont t ht)
  subst x
  exact ⟨s,ray k.le,r,b,H,e,f,d,u,start,cont⟩

def states (p w : ℝ → Triple) (T : ℝ) (d : Bool) : State :=
  relative (p (rate d*T),w (rate d*T))

theorem chart (c : m.CartesianMotion I p w) (ray : Ici 0 ⊆ I)
    (x : p 0=P) (y : w 0=V₀) :
    ∃ a b u, Scalene a ∧ DoubleBands.Bounds a ∧ TailChart.Branch m a 0 u ∧
      ExitTransverse.cut a b≠0 ∧
      ∀ᶠ t in atTop, states p w (Real.exp t)=DoubleShear.view a b u (LogShear.sample t 0) := by
  have init : ((p 0).pair,(w 0).pair)=(q,v) := by
    rw [x,y,←Outward.Example.positions,←velocities,m.body_pair,m.body_pair]
  obtain ⟨a,l,k⟩ := Outward.terminal c.project init ray passes.start
  have o := (passes.box.ordinary k).1
  have bands := DoubleBands.bands c.project init ray l
  have h := bands.scalene o
  obtain ⟨s,i,r,b,H,e,f,d,u,start,cont⟩ := enter c.project ray l h
  have n : ExitTransverse.cut a b≠0 := by
    intro g
    obtain ⟨j,hj,z⟩ := (ExitNormal.classified u d o).mpr (ExitTransverse.zero.mp g)
    rw [start] at z
    have out : ExitSpatial.outside (p 0,w 0) := by
      rw [x,y,←Outward.Example.positions,←velocities];exact passes.outside
    exact ExitSpatial.stays c (ray self_mem_Ici) i out j hj ((ExitNormal.actual hj).mp z)
  obtain ⟨U,A⟩ := TailChart.solve m (free_zero u.away)
  exact ⟨a,physical a b r,U,h,bands.bounds,A,DoubleUnits.transverse e n,
    both (z:=fun t => ((p t).pair,(w t).pair)) e f u A cont⟩

end
end Three.DoubleEntry
