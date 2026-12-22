import RaySpinLevel

/-! The transverse reading from the residue equations is a component of angular momentum. -/
namespace Three.RaySpin
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RaySeed RayRows FlightSpin
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {l U : V ℝ} {E : ℝ}

lemma read (w : Ordered v e x y) (j : l ⋆₃ e=0) (m : Data) (b : Point) :
    (l ×₃ e) ⋆₃ Jm m b v =
      RayMass.B m x y * RayFrame.pos l b .x + RayMass.A m x y * RayFrame.pos l b .y := by
  rw [FlightSpin.edges,w.first,w.second,w.third,at_z b]
  simp only [dot_add,dot_mul,RayAngle.gram,j,w.unit,RayMass.A,RayMass.B,StraightRows.left,
    StraightRows.right,RayFrame.pos]
  ring

theorem nonzero (th : Thin m r E ℓ n) (sc : Scales m g d 1)
    (p : Sol m g v b H) (k : ready m r n g d v b H)
    (w : Ordered v e x y) (irr : Irregular m x y) (u : escapes e b) :
    ℓ≠0 := by
  obtain ⟨l,j,z⟩:=u
  intro r
  have i:=intercept th.1 sc p k
  rw [r,smul_zero] at i
  have f:=(smul_eq_zero.mp i).resolve_left sc.distance.ne'
  have t:=RayRows.spin th sc p k w irr j z
  rw [←read w j,f] at t
  simp [dot3] at t

end
end Three.RaySpin
