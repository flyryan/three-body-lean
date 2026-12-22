import ExitSmoothFinal

/-! Convergence of the primitive when both integrand and endpoint vary. -/
namespace Three.ExitMoment
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight 
variable {α : Type} {l : Filter α} {x : α → Track} {y : Track} {s : ℝ}
  {a : α → ℝ} {w : α → Seg} {z : Seg} {r : α → J} {u : J}


lemma area (c : Tendsto w l (𝓝 z)) (d : Tendsto r l (𝓝 u)) :
    Tendsto (fun i=>TailKernel.area (w i) (r i)) l (𝓝 (TailKernel.area z u)) := by
  have a:=((avg 1).continuous.tendsto z).comp c
  have b:=(continuous_subtype_val.tendsto u).comp d
  have g:=b.mul (a.eval d)
  simpa only [Function.comp_def,avg_value,one_mul,TailKernel.stretch] using g

lemma moment (c : Tendsto w l (𝓝 z)) (d : Tendsto r l (𝓝 u)) :
    Tendsto (fun i=>TailKernel.moment (w i) (r i)) l (𝓝 (TailKernel.moment z u)) :=
  area (tendsto_const_nhds.mul c) d

lemma first (c : Tendsto x l (𝓝 y)) (d : Tendsto r l (𝓝 u)) :
    Tendsto (fun i=>P (x i) (r i)) l (𝓝 (P y u)) :=
  tendsto_pi_nhds.mpr fun j=>area (tendsto_pi_nhds.mp c j) d

lemma second (c : Tendsto x l (𝓝 y)) (d : Tendsto r l (𝓝 u)) :
    Tendsto (fun i=>M (x i) (r i)) l (𝓝 (M y u)) :=
  tendsto_pi_nhds.mpr fun j=>moment (tendsto_pi_nhds.mp c j) d

end
end Three.ExitMoment
