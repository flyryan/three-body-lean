import MixedReadFinal

/-! Any fixed linear map is given by polynomial expressions in the six entries. -/
namespace Three.MixedGraph
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow SampleTerm SampleTuple SampleMode SampleSwap SampleLimit
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {ι : Type} {X Y A D : Input ι Point} {U : Point → Point} {L : Point →ₗ[ℝ] ℝ} {T : Point →ₗ[ℝ] Point}


lemma formula (L : Point →ₗ[ℝ] ℝ) (x : Point) :
    L x = ∑ i : Idx, x i * L (Pi.single i (1:ℝ)) := by
  have e : ∑ i : Idx,x i • (Pi.single i (1:ℝ) : Point)=x := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = L (∑ i : Idx,x i • (Pi.single i (1:ℝ) : Point)) := by rw [e]
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]

lemma scalar (L : Point →ₗ[ℝ] ℝ) (a : Row X) :
    Term (fun s t x => L (X s t x)) := by
  conv => arg 1; ext s t x; rw [formula L]
  exact Term.sum (F:=fun i s t x => X s t x i * L (Pi.single i (1:ℝ)))
    Finset.univ fun i _ => (a i).mul (Term.const _)

lemma vector (T : Point →ₗ[ℝ] Point) (a : Row X) :
    Row (fun s t x => T (X s t x)) :=
  fun i => scalar ((LinearMap.proj i).comp T) a

end
end Three.MixedGraph
