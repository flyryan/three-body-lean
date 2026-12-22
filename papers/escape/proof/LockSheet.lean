import LockPieces

namespace Three.Locked
noncomputable section
open Filter Topology RealPhase ExitWave ExitPlane ExitLine ImpulseGeometry ImpulseSieve
  ExitColumn ExitKernel ExitAngle OpenImpulse
variable {v b q q' Y : Point} {m : Data} {g δ s t : ℝ} {x y z : V ℝ}

/-! Express the weighted scalar as the normalized two-variable
sheet over a neighborhood of zero. -/

namespace Axes
variable (R : Axes v)

lemma tie_x {k z α β : ℝ} (n : k≠0) (w : 1+β≠0) :
    piece v (R.place k z α β) .x=
      k⁻¹ • R.xy (lateral k z R.h α β) (vertical k z R.h α β) := by
  have i:=R.tiedPiece (q:=R.place k z α β) (i:=.x) (T:=z+α) n w
    (show (1:ℝ)^2=1 by norm_num) (by rw [one_mul,R.first]) (by rw [one_mul,R.placeX])
  simpa only [one_mul] using! i

lemma tie_y {k z α β : ℝ} (n : k≠0) (w : 1+ -β≠0) :
    piece v (R.place k z α β) .y=
      k⁻¹ • R.xy (lateral k z R.h (-α) (-β)) (-vertical k z R.h (-α) (-β)) := by
  have i:=R.tiedPiece (q:=R.place k z α β) (i:=.y) (T:=z+ -α) n w
    (show (-1:ℝ)^2=1 by norm_num) (by rw [neg_one_mul,R.second]) (by rw [neg_one_mul,R.placeY])
  simpa only [neg_one_mul] using! i

lemma normUnit (k a b : ℝ) :
    (k⁻¹ • R.xy a b) ⋆₃ (k⁻¹ • R.xy a b) = R.L/k^2*(a^2+b^2) := by
  rw [mul_dot,dot_mul,R.inner]
  ring

lemma diagonal {k z α β : ℝ} (n : k≠0) (u : 1+β≠0) (w : 1+ -β≠0) :
    let q:=R.place k z α β
    piece v q .x ⋆₃ piece v q .x + piece v q .y ⋆₃ piece v q .y =
      R.L/k^2*(2*R.dens*own k z α β) := by
  dsimp only
  rw [R.tie_x n u,R.tie_y n w,R.normUnit,R.normUnit,neg_sq,own_norm n u,own_norm n w,
    dens,own]
  ring

lemma common {k z α β : ℝ} (n : k≠0) (u : 1+β≠0) (w : 1+ -β≠0) :
    let q:=R.place k z α β
    piece v q .x ⋆₃ piece v q .y=R.L/k^2*bridge k z R.h (1-R.h^2) α β := by
  dsimp only
  rw [R.tie_x n u,R.tie_y n w,mul_dot,dot_mul,R.inner,←bridge_dot u w]
  ring

lemma crossing {k z α β : ℝ} (n : k≠0) (u : 1+β≠0) (w : 1+ -β≠0) :
    let q:=R.place k z α β
    (piece v q .x+piece v q .y) ⋆₃ piece v q .z=R.L/k^2*meeting k z R.h α β := by
  dsimp only
  rw [R.tie_x n u,R.tie_y n w,R.straightPiece n (R.placeZ k z α β)]
  simp only [add_dot,mul_dot,dot_mul,R.inner,meeting,lateralSum,verticalGap]
  ring

lemma radial {k z α β : ℝ} (n : k≠0) :
    let q:=R.place k z α β
    piece v q .z ⋆₃ piece v q .z= R.L/k^2*sideSq k (z-R.h) (R.h*α+β) := by
  dsimp only
  rw [R.straightPiece n (R.placeZ k z α β),R.normUnit,sideSq]

lemma scalar {k z α β : ℝ} (m : Data) (g : ℝ) (n : k≠0) (u : 1+β≠0) (w : 1+ -β≠0) :
    energy m v g (R.place k z α β) =
    R.L/k^2*sheet k z R.h m.m₁ m.m₂ (ExitColumn.wt v g .x) (ExitColumn.wt v g .z) α β := by
  rw [energy,massForm,R.diagonal n u w,R.common n u w,R.crossing n u w,
    R.radial n,sheet,dens]
  ring

end Axes

end
end Three.Locked
