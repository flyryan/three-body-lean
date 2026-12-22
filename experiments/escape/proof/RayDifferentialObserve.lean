import RayPieceFinal

/-! A fixed scalar component of any edge and its directional derivative. -/
namespace Three.RayDifferential
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {Z : ℝ → Point}

def look (n : V ℝ) (i : Edge) : Observe where
  toFun p := n ⋆₃ edgeAt p i
  map_add' p q := by rw [PathForce.edge_add,dot_add]
  map_smul' r p := by rw [PathForce.edge_smul,dot_mul,RingHom.id_apply,smul_eq_mul]

lemma look_rate (u : HasDerivAt X b t) (n : V ℝ) (i : Edge) :
    HasDerivAt (fun r=>n ⋆₃ edgeAt (X r) i) (n ⋆₃ edgeAt b i) t :=
  read u (look n i)

lemma mixed {a : ℝ} {f G : ℝ → ℝ} (h : DifferentiableAt ℝ f t)
    (k : HasDerivAt G a t) (z : G t=0) :
    HasDerivAt (fun r=>f r * G r) (f t*a) t := by
  have d:=h.hasDerivAt.mul k
  rw [z,mul_zero,zero_add] at d
  exact d

lemma dot_smooth (u : HasDerivAt X b t) (k : HasDerivAt Z Y t) (i : Edge) :
    DifferentiableAt ℝ (fun r=>edgeAt (X r) i ⋆₃ edgeAt (Z r) i) t := by
  have h (j : Fin 3) := (hasDerivAt_pi.mp (read u (component i)) j).mul
    (hasDerivAt_pi.mp (read k (component i)) j)
  exact (((h 0).add (h 1)).add (h 2)).differentiableAt

end
end Three.RayDifferential
