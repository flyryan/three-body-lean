import ExitWitnessDrift

/-! All three position quotients and all three velocities have the prescribed limits. -/
namespace Three.ExitWitness
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitScalene RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {d : ℝ} {p u : ℝ→Triple} {w : Triple}


def tends (p : ℝ→Triple) (w : Triple) : Prop :=
    Tendsto (fun t=>(p t).a) atTop (𝓝 w.a) ∧
    Tendsto (fun t=>(p t).b) atTop (𝓝 w.b) ∧
    Tendsto (fun t=>(p t).c) atTop (𝓝 w.c)

lemma combined {f : ℝ→Point} (m : Data) (d : V ℝ) (a : Tendsto f atTop (𝓝 v)) :
    tends (fun t=>move d (m.body (f t))) (move d (m.body v)) := by
  have e (i : Edge) : Tendsto (fun t=>edgeAt (f t) i) atTop (𝓝 (edgeAt v i)) :=
    tendsto_pi_nhds.mpr fun j=>(ExitVariation.edge_cont i j).continuousAt.tendsto.comp a
  have q:= (((e .x).const_smul (m.m₂+m.m₃)).add
    ((e .y).const_smul m.m₃)).const_smul m.mass⁻¹
  exact ⟨q.neg.add_const d,(q.neg.add (e .x)).add_const d,
    ((q.neg.add (e .x)).add (e .y)).add_const d⟩

lemma slope (m : Data) (d : V ℝ) (a : ExitSpeed.flight v z) :
    tends (fun t=>ScaleRay.times3 t⁻¹ (move (t • d) (m.body (z t).1)))
      (move d (m.body v)) := by
  have e : ∀ᶠ t in atTop,
      move d (m.body (t⁻¹ • (z t).1)) =
      ScaleRay.times3 t⁻¹ (move (t • d) (m.body (z t).1)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t i
    rw [ScaleRay.body_scale]
    simp only [move,ScaleRay.times3,smul_add,inv_smul_smul₀ i.ne']
  obtain ⟨x,y,w⟩:=combined m d a
  exact ⟨x.congr' (e.mono fun _ j=>congrArg Triple.a j),
    y.congr' (e.mono fun _ j=>congrArg Triple.b j),w.congr' (e.mono fun _ j=>congrArg Triple.c j)⟩

end
end Three.ExitWitness
