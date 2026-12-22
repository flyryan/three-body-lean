import ExitMomentKernel

/-! Convergence of moving primitives in the physical clock. -/
namespace Three.ExitMoment
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight 
variable {α : Type} {l : Filter α} {x : α → Track} {y : Track} {s : ℝ}
  {a : α → ℝ} {w : α → Seg} {z : Seg} {r : α → J} {u : J}


lemma clock_limit (d : Tendsto a l (𝓝 s)) (b : 1<s) :
    Tendsto (fun i=>clock (a i-4)) l (𝓝 (clock (s-4))) :=
  (clock_rate (T:=s-4) (by linarith)).continuousAt.tendsto.comp (d.sub_const 4)

lemma first_time (c : Tendsto x l (𝓝 y)) (d : Tendsto a l (𝓝 s)) (b : 1<s) :
    Tendsto (fun i=>P (x i) (clock (a i-4))) l (𝓝 (P y (clock (s-4)))) := by
  have e:= (continuous_clip.tendsto _).comp (clock_limit d b)
  have w:= first c e
  rw [clip_eq (clock_mem (T:=s-4) (by linarith))] at w
  apply w.congr'
  filter_upwards [d.eventually (lt_mem_nhds b)] with i h
  simp only [Function.comp_apply,clip_eq (clock_mem (T:=a i-4) (by linarith))]

lemma second_time (c : Tendsto x l (𝓝 y)) (d : Tendsto a l (𝓝 s)) (b : 1<s) :
    Tendsto (fun i=>M (x i) (clock (a i-4))) l (𝓝 (M y (clock (s-4)))) := by
  have e:= (continuous_clip.tendsto _).comp (clock_limit d b)
  have w:= second c e
  rw [clip_eq (clock_mem (T:=s-4) (by linarith))] at w
  apply w.congr'
  filter_upwards [d.eventually (lt_mem_nhds b)] with i h
  simp only [Function.comp_apply,clip_eq (clock_mem (T:=a i-4) (by linarith))]

end
end Three.ExitMoment
