import OpenBendLine

/-! A transverse derivative paired with the other velocity has a denominator-free formula. -/
namespace Three.OpenBend
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology OpenBarrier OpenReading OpenRadial OpenEqual
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ} {a b c : ℝ}


lemma shear (k : edgeAt q i = a • edgeAt v i + b • edgeAt v j)
    (l : edgeAt Y i = c • edgeAt v j) :
    edgeAt (b • Y - c • q) i = (-(c*a)) • edgeAt v i := by
  rw [sub_eq_add_neg,←neg_smul,PathForce.edge_add,PathForce.edge_smul,PathForce.edge_smul,k,l]
  funext r
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem cross_read (p : Apart v) (n : impact v i q ≠ 0)
    (k : edgeAt q i = a • edgeAt v i + b • edgeAt v j)
    (l : edgeAt Y i = c • edgeAt v j) :
    b^2 * (edgeAt v j ⋆₃ bend v q i Y) = -c * speed v i := by
  have u := axial_zero p q (shear k l)
  rw [map_sub,map_smul,map_smul,sub_eq_zero,own p n] at u
  have r := pair_beta p n
  rw [k,add_dot,mul_dot,mul_dot,perp_beta p,mul_zero,zero_add] at r
  rw [sq,mul_assoc,←dot_mul,u,dot_mul,←zero_sub (beta v q i),dot_sub,dot_zero,←r]
  ring

end
end Three.OpenBend
