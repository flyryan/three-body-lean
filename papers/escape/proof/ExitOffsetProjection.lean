import ExitOffsetExistence

/-! The normal projection of the physical relative positions has a finite limit. -/
namespace Three.ExitOffset
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve RealPhase.Data RealPhase.Data.Restriction ExitMirror Set ExitNormal
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track} {I : Set ℝ} {z : ℝ → State} {d : ℝ} {x : State} {r : Snapshot}


lemma add (v x y : Point) : normal v (x+y)=normal v x+normal v y := by
  rw [normal,map_add,normal,normal]
  abel

lemma projection (p : Sol m g v b H) :
    Tendsto (fun T=>normal v (pos m g v b H T)) atTop (𝓝 (normal v b)) := by
  have h := (ExitBearing.late (R m v H) (R_zero m _ p.at_zero)).const_smul (2*g)
  rw [smul_zero] at h
  have z : Continuous (normal v) := continuous_id.sub
    ((ExitMirror.turn (pole v)).continuous_of_finiteDimensional)
  have w := (z.continuousAt.tendsto.comp h).const_add (normal v b)
  have e : normal v 0=0 := by rw [normal,map_zero,sub_zero]
  rw [e,add_zero] at w
  apply w.congr
  intro T
  simp only [Function.comp_apply,TailFlight.pos,add,scale,vanishes,force_zero,smul_zero,
    zero_add,add_zero]

lemma physical (p : Sol m g v (d⁻¹ • b) H) (a : Scales m g d 1) :
    Tendsto (fun T=>normal v (run m g v (d⁻¹ • b) H 1 d 1 T).1) atTop (𝓝 (normal v b)) := by
  have k := (projection p).comp
    (tendsto_id.const_mul_atTop (div_pos one_pos a.distance))
  have w := k.const_smul d
  rw [scale,smul_inv_smul₀ a.distance.ne'] at w
  apply w.congr
  intro t
  simp only [run,TailFlight.factor,one_mul,id_eq,Function.comp_apply,scale]

end
end Three.ExitOffset
