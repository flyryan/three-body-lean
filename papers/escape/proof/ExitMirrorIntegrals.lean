import ExitMirrorForce

/-! Reflection commutes with both moments of a vector-valued path. -/
namespace Three.ExitMirror
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve 
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track}


lemma expand (n : V ℝ) (x : Point) (i : Idx) :
    turn n x i = ∑ j : Idx, turn n (Pi.single j (1:ℝ)) i * x j := by
  have h : ∑ j : Idx,x j • (Pi.single j (1:ℝ) : Point)=x := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = turn n (∑ j : Idx,x j • (Pi.single j (1:ℝ) : Point)) i := by rw [h]
    _ = _ := by simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      mul_comm]

lemma integral (n : V ℝ) (H : Track) (φ : Seg →L[ℝ] ℝ) :
    (fun i=>φ (reflect n H i)) = turn n (fun i=>φ (H i)) := by
  funext i
  have w : reflect n H i = ∑ j : Idx,turn n (Pi.single j (1:ℝ)) i • H j := by
    ext r
    rw [ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
    exact expand n (view H r) i
  rw [w,expand]
  simp only [map_sum,map_smul,smul_eq_mul]

lemma area (n : V ℝ) (H : Track) (r : J) :
    P (reflect n H) r=turn n (P H r) := by
  unfold TailKernel.P
  simpa only [evalP_eq] using! integral n H (evalP r)

lemma moment (n : V ℝ) (H : Track) (r : J) :
    M (reflect n H) r=turn n (M H r) := by
  unfold TailKernel.M
  simpa only [evalM_eq] using! integral n H (evalM r)

lemma kernel (n : V ℝ) (H : Track) (r : J) :
    view (L (reflect n H)) r=turn n (view (L H) r) := by
  by_cases e : (r:ℝ) = 0
  · have f : r=0 := Subtype.ext e
    rw [f,L_zero,L_zero,map_zero]
  apply smul_right_injective Point e
  dsimp only
  rw [L_equation,←map_smul,L_equation,map_smul,map_sub,map_smul,area,moment]

end
end Three.ExitMirror
