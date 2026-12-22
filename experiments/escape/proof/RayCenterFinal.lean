import RayCenterGravity

/-! Distinct clocks are equivalent to a noncentral diagram. -/
namespace Three.RayCenter
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayForce RayChange RayMass RayTest
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} {a u c : ℝ} {f : ℝ → ℝ} {δ : ℝ}

lemma not_scale (r : RayTest.Ordered v e x y) (m : Data) :
    Irregular m x y ↔ ¬∃ a : ℝ, PathForce.A m v=a • v := by
  constructor
  · rintro h ⟨t,f⟩
    have k (i : Edge) : rate m x y i=t := by
      have p:=scalar r m i
      rw [f,PathForce.edge_smul,r.edge,smul_smul,smul_smul] at p
      have z:=congrArg (fun w=>e ⋆₃ w) p
      simp only [dot_mul,r.unit,mul_one] at z
      exact mul_right_cancel₀ (r.gap i).ne' z.symm
    exact h ((k .y).trans (k .x).symm)
  · intro h k
    apply h
    refine ⟨rate m x y .x,ExitMirror.edge_ext ?_ ?_⟩
    · rw [PathForce.edge_smul,scalar r]
    rw [PathForce.edge_smul,scalar r,k]

lemma unequal (h : Irregular m x y) : m.m₁=m.m₃ → x≠y := by
  rintro t rfl
  apply h
  simp only [rate,force,gaps,cols,tri,entries,coupling,Data.leftMass,Data.rightMass,t]
  ring

theorem reference (r : RayTest.Ordered v e x y) (h : Irregular m x y) (z : δ≠0) :
    FrameData v (offset m v δ) e x y (δ*rate m x y .x) (δ*rate m x y .y)
      (δ*rate m x y .z) where
  toOrdered := r
  clock := ⟨r.left,r.right,fun f=>h (mul_left_cancel₀ z f),by linear_combination δ*shifts r m⟩
  off i := by
    rw [offset,PathForce.edge_smul,scalar r,smul_smul]
    cases i <;> rfl

end
end Three.RayCenter
