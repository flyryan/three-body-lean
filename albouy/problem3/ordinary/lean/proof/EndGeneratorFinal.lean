import EndGeneratorResponse

/-! Subtracting the generators cancels the unknown launch derivative. -/
namespace Three.EndGenerator
noncomputable section
open RealPhase PathForce TailChart LaunchChart MassForm FreeTangent FreeImpulse Filter Topology
variable {m : Data} {σ s k : ℝ} {x y z p : State} {h : ℝ → State}


theorem cancel (m : Data) (f : Clear x) (z : State) :
    response m (-1) x z - response m 1 x z = FreeImpulse.bracket m x := by
  have d := ((first_at m (σ:=1) (by norm_num) f).differentiableAt.hasFDerivAt.sub
    (first_at m (σ:= -1) (by norm_num) f).differentiableAt.hasFDerivAt).fderiv
  change fderiv ℝ (gap m) x = _ at d
  rw [FreeImpulse.bracket,d]
  simp only [response,DX,gap,Prod.snd_sub,map_sub,sub_apply]
  apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] <;> abel

def difference (P : Portal m 1 x) (Q : Portal m (-1) x) (z : Bundle) :=
  slope Q z - slope P z

theorem equal_zero (P : Portal m σ x) : slope P (0,x) = X m x := by
  simp [slope,P.W0]

theorem difference_zero (P : Portal m 1 x) (Q : Portal m (-1) x) :
    difference P Q (0,x)=0 := by simp only [difference,equal_zero,sub_self]

theorem difference_rate (P : Portal m 1 x) (Q : Portal m (-1) x)
    (f : Clear x) (r : h 0=x) (d : HasDerivAt h z 0) :
    HasDerivAt (fun k => difference P Q (k,h k)) (FreeImpulse.bracket m x) 0 := by
  rw [← cancel m f z]
  exact (slope_rate Q (by norm_num) f r d).sub (slope_rate P (by norm_num) f r d)

end
end Three.EndGenerator
