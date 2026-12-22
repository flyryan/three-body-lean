import RayForceFields

/-! Differentiate the impulse in its own direction along a displaced ray. -/
namespace Three.RayForce
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame 
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} 

lemma cross_term (k : RayFrame.On e D H v (X t)) (u : HasDerivAt X b t)
    (m : Data) (g : ℝ) (i : Edge) (h : n ⋆₃ e=0) :
    HasDerivAt (fun r=>n ⋆₃ diff v (X r) i (OpenImpulse.U m v g (X r)))
      (g*mixed m D H (pos n b) i) t := by
  have z:=RayDifferential.at_site k.apart k.ahead u (OpenImpulse.derivative k.apart k.ahead u m g)
    (k i) h (RayFrame.zero k m g h i)
  convert z using 1
  unfold mixed
  rw [show n ⋆₃ edgeAt (DU m v g (X t) b) i = _ from side k m g i h b,
    show e ⋆₃ edgeAt (OpenImpulse.U m v g (X t)) i = _ from radial k m g i,RayFrame.pos]
  ring

lemma inward (k : RayFrame.On e D H v q) (m : Data) (g : ℝ) (i : Edge) :
    e ⋆₃ diff v q i (OpenImpulse.U m v g q) = -g*radialSum m D H i / H i^2 := by
  rw [(k i).tangent,
    show e ⋆₃ edgeAt (OpenImpulse.U m v g q) i = _ from radial k m g i,neg_mul]

end
end Three.RayForce
