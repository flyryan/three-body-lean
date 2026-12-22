import ExitRateFinal

/-! Scalene velocity triangles and the three inverse-cube weights. -/
namespace Three.ExitPlane
noncomputable section
open RealPhase ImpulseGeometry ImpulseSieve 
variable {q v w : Point} {m : Data} {δ h t : ℝ} {i j : Edge}


structure Scalene (v : Point) : Prop where
  open_area : pole v≠0
  unequal : ∀ i j,i≠j→speed v i≠speed v j

lemma Scalene.moves (p : Scalene v) (i : Edge) : edgeAt v i≠0 :=
  velocity_edges p.open_area i

lemma Scalene.positive (p : Scalene v) (i : Edge) : 0<speed v i :=
  (RealPhase.sq_nonneg _).lt_of_ne (self_ne (p.moves i)).symm

lemma Scalene.apart (p : Scalene v) : Apart v :=
  fun i=>(length_pos_iff _).mpr (p.moves i)

lemma Scalene.cube (p : Scalene v) (i : Edge) : invCube v i≠0 :=
  pow_ne_zero _ (inv_ne_zero (p.apart i))

lemma Scalene.different (p : Scalene v) (a : i≠j) : invCube v i ≠ invCube v j := by
  intro eq
  apply p.unequal i j a
  have u := congrArg (fun t : ℝ => t^2)
    (inv_injective ((show Odd 3 by decide).pow_injective eq))
  simpa only [speed,norm2,RealPhase.dist,Real.sq_sqrt (RealPhase.sq_nonneg _)] using u

lemma Scalene.turn (p : Scalene v) (m : Data) (i : Edge) : torque m v i ≠ 0 := by
  cases i
  · exact mul_ne_zero m.h₃.ne' (sub_ne_zero.mpr (p.different (show Edge.y≠.z by decide)))
  · exact mul_ne_zero m.h₁.ne' (sub_ne_zero.mpr (p.different (show Edge.z≠.x by decide)))
  · exact mul_ne_zero m.h₂.ne' (sub_ne_zero.mpr (p.different (show Edge.x≠.y by decide)))

end
end Three.ExitPlane
