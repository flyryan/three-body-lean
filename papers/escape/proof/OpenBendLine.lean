import OpenEqualFinal

/-! The normalized transverse vector and its derivative on a nonradial side. -/
namespace Three.OpenBend
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology OpenBarrier OpenReading OpenRadial OpenEqual
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ} {a b c : ℝ}


lemma perp_beta (p : Apart v) (q : Point) (i : Edge) :
    edgeAt v i ⋆₃ beta v q i = 0 := by
  rw [beta,dot_mul,OpenHeights.side p,mul_zero]

lemma perp_bend (p : Apart v) (q : Point) (i : Edge) (Y : Point) :
    edgeAt v i ⋆₃ bend v q i Y=0 := by
  rw [delta_apply,dot_mul,dot_sub,OpenHeights.side p,dot_mul,perp_beta p,mul_zero,
    sub_zero,mul_zero]

lemma pair_beta (p : Apart v) (k : impact v i q≠0) :
    edgeAt q i ⋆₃ beta v q i = speed v i := by
  have r:=OpenHeights.self p q i
  rw [radial_apply,div_eq_iff (speed_ne p i)] at r
  rw [beta,dot_mul,dot_comm _ (impact v i q),r,
    inv_mul_cancel_left₀ (OpenHeights.height p k).ne']

lemma own (p : Apart v) (k : impact v i q≠0) :
    bend v q i q = -beta v q i := by
  have e : (2*liftSq v q i) • beta v q i = (2:ℝ) • impact v i q := by
    rw [beta,mul_smul,smul_inv_smul₀ (OpenHeights.height p k).ne']
  have f : impact v i q - (2:ℝ) • impact v i q = -impact v i q := by rw [two_smul]; abel
  rw [delta_apply,OpenHeights.self p,e,f,smul_neg]
  rfl

lemma axial_zero (p : Apart v) (q : Point) (h : edgeAt Y i = s • edgeAt v i) :
    bend v q i Y = 0 := by
  have r : radial v q i Y=0 := by
    rw [radial_apply,h,dot_mul,dot_comm _ (edgeAt v i),OpenHeights.side p,mul_zero,zero_div]
  rw [delta_apply,flat_of_parallel p h,r,mul_zero,zero_smul,sub_zero,smul_zero]

end
end Three.OpenBend
