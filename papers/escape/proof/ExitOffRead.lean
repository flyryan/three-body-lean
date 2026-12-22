import ExitOffPole

/-! The off-diagonal input and the sum over all inputs are both visible. -/
namespace Three.ExitOff
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}


lemma detect (p : Scalene v) (d : δ≠0) (n : g≠0)
    (e : (edgeAt v i ×₃ edgeAt Y i) ⋆₃ pole v≠0) :
    pick m v i ((table m v (offset m v δ) g).d i Y) ≠ 0 := by
  rw [table_d]
  refine ExitColumn.survives p m n (delta_perp p _ _ _) ?_
  rw [measured p m d]
  exact div_ne_zero (neg_ne_zero.mpr e) (ExitLine.positive p m d i).ne'

lemma other (p : Scalene v) (m : Data) (d : δ≠0) (n : g≠0) (a : i≠j) :
    pick m v i ((table m v (offset m v δ) g).d i ((table m v (offset m v δ) g).a j))≠0 := by
  apply detect p d n
  rw [table_a,drive,ExitColumn.edge,cross_scaled,mul_dot]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (weight_ne p n j) (coupling_ne m j i)))
    (area p a)

lemma sum_reading (p : Scalene v) (m : Data) (d : δ≠0) (n : g≠0) (i : Edge) :
    total (table m v (offset m v δ) g) i (pick m v i) ≠0 := by
  have r : pick m v i ((table m v (offset m v δ) g).d i (tri (drive m v g))) ≠0 := by
    apply detect p d n
    rw [total_drive,PathForce.edge_smul,cross_scaled,relative_torque,mul_dot,mul_dot]
    exact mul_ne_zero (neg_ne_zero.mpr n) (mul_ne_zero (p.turn m i) (self_ne p.open_area))
  simpa only [total,tri,map_add,table_a] using r

end
end Three.ExitOff
