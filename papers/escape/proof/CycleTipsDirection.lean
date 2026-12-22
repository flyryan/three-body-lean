import CycleIdealFinal

/-! Two relative vectors after cycling the three labels. -/
namespace Three.CycleTips
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid ImpulseSieve CycleMass
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


def move (b : Point) : Point := pack (edgeAt b .y) (-edgeAt b .z)

lemma first (b : Point) : edgeAt (move b) .x=edgeAt b .y :=
  funext fun _=>at_x _ _

lemma second (b : Point) : edgeAt (move b) .y=-edgeAt b .z :=
  funext fun _=>at_y _ _

lemma third (b : Point) : edgeAt (move b) .z=-edgeAt b .x := by
  rw [at_z,first,second,at_z]
  abel

lemma normal (b : Point) : pole (move b)=pole b := by
  rw [pole,pole,first,second,at_z]
  funext i
  fin_cases i <;> simp [cross] <;> ring

lemma lengths (b : Point) :
    speed (move b) .x=speed b .y ∧ speed (move b) .y=speed b .z ∧
    speed (move b) .z=speed b .x := by
  simp [speed,first,second,third,norm2,dot3]

end
end Three.CycleTips
