import TailActionLinear

/-! Both Volterra integrals respect the same linear action. -/
namespace Three.TailAction
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve
variable {m : Data} {T : Point →ₗ[ℝ] Point} {v q b : Point} {g s t : ℝ} {H : Track}


lemma expand (T : Point →ₗ[ℝ] Point) (x : Point) (i : Idx) :
    T x i = ∑ j : Idx, T (Pi.single j (1:ℝ)) i * x j := by
  have h : ∑ j : Idx,x j • (Pi.single j (1:ℝ) : Point)=x := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = T (∑ j : Idx,x j • (Pi.single j (1:ℝ) : Point)) i := by rw [h]
    _ = _ := by simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      mul_comm]

lemma integral (T : Point →ₗ[ℝ] Point) (H : Track) (φ : Seg →L[ℝ] ℝ) :
    (fun i=>φ (moveBy T H i)) = T (fun i=>φ (H i)) := by
  funext i
  have w : moveBy T H i = ∑ j : Idx,T (Pi.single j (1:ℝ)) i • H j := by
    ext r
    rw [ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
    exact expand T (view H r) i
  rw [w,expand]
  simp only [map_sum,map_smul,smul_eq_mul]

lemma area (T : Point →ₗ[ℝ] Point) (H : Track) (r : J) :
    P (moveBy T H) r=T (P H r) := by
  unfold TailKernel.P
  simpa only [evalP_eq] using! integral T H (evalP r)

lemma moment (T : Point →ₗ[ℝ] Point) (H : Track) (r : J) :
    M (moveBy T H) r=T (M H r) := by
  unfold TailKernel.M
  simpa only [evalM_eq] using! integral T H (evalM r)

lemma kernel (T : Point →ₗ[ℝ] Point) (H : Track) (r : J) :
    view (L (moveBy T H)) r=T (view (L H) r) := by
  by_cases e : (r:ℝ) = 0
  · have f : r=0 := Subtype.ext e
    rw [f,L_zero,L_zero,map_zero]
  apply smul_right_injective Point e
  dsimp only
  rw [L_equation,←map_smul,L_equation,map_smul,map_sub,map_smul,area,moment]


end
end Three.TailAction
