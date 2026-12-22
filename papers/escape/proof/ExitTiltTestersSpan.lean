import ExitTiltTestsFinal

/-! Expansion in the first two independent cyclic velocities. -/
namespace Three.ExitTiltTesters
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests 
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


lemma double_expansion (x y z : V ℝ) (d : x ×₃ y≠0) (a : (x ×₃ y) ⋆₃ z=0) :
    ∃ r s : ℝ,r • x+s • y=z := by
  let c:=x ×₃ y
  have n : c ⋆₃ c≠0:=self_ne d
  have t : (c ⋆₃ c) • z=((c ×₃ z) ⋆₃ y) • x-((c ×₃ z) ⋆₃ x) • y := by
    calc
      _=(c ×₃ z) ×₃ c := by rw [cross_double,show c ⋆₃ z=0 from a,zero_smul,sub_zero]
      _=_ := double_cross (c ×₃ z) x y
  refine ⟨(c ⋆₃ c)⁻¹*((c ×₃ z) ⋆₃ y),-((c ⋆₃ c)⁻¹*((c ×₃ z) ⋆₃ x)),?_⟩
  rw [neg_smul,←sub_eq_add_neg,mul_smul,mul_smul,←smul_sub,←t,inv_smul_smul₀ n]

lemma plane (p : Scalene v) (a : axis v ⋆₃ x=0) :
    ∃ r s : ℝ,r • cyc v .x+s • cyc v .y=x := by
  have u:=(length_pos_iff _).mpr p.open_area
  rw [ExitSpinPlane.axis,SpanSpace.direction,mul_dot] at a
  simp only [cyc,direct_apply,orient,one_smul]
  exact double_expansion _ _ _ p.open_area
    ((mul_eq_zero.mp a).resolve_left (inv_ne_zero u))

end
end Three.ExitTiltTesters
