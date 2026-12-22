import RayEntryTransfer

/-! An intercept with zero transverse projection forces the entire motion onto one fixed line. -/
namespace Three.RayEntry
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter OpenEntry ExitEntry RayRegion RaySeed RealPhase.Data.Restriction RealPhase.Data.Frame
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {E : ℝ} {I : Set ℝ} {p l : ℝ → Triple} {z : ℝ → State}

lemma on_axis (k : e ⋆₃ e=1)
    (h : ∀ n : V ℝ, n ⋆₃ e=0 → n≠0 → inPlane n r) :
    LineLaunch.AlongLine r := by
  have z (n : V ℝ) (j : n ⋆₃ e=0) :
      Ruler.x r.1.pair ⋆₃ n = 0 ∧ Ruler.y r.1.pair ⋆₃ n = 0 ∧
      Ruler.x r.2.pair ⋆₃ n = 0 ∧ Ruler.y r.2.pair ⋆₃ n = 0 := by
    by_cases a : n=0
    · simp [a,dot3]
    exact h n j a
  have a:=RaySpin.span (U:=Ruler.x r.1.pair) k fun n j => (dot_comm _ _).trans (z n j).1
  have b:=RaySpin.span (U:=Ruler.y r.1.pair) k fun n j => (dot_comm _ _).trans (z n j).2.1
  have c:=RaySpin.span (U:=Ruler.x r.2.pair) k fun n j => (dot_comm _ _).trans (z n j).2.2.1
  have d:=RaySpin.span (U:=Ruler.y r.2.pair) k fun n j => (dot_comm _ _).trans (z n j).2.2.2
  change Ruler.x r.1.pair ×₃ Ruler.y r.1.pair=0 ∧
    Ruler.x r.1.pair ×₃ Ruler.x r.2.pair=0 ∧ Ruler.x r.1.pair ×₃ Ruler.y r.2.pair=0
  rw [a,b,c,d]
  simp only [scaled_cross,cross_scaled,cross_self,smul_zero,and_self]

end
end Three.RayEntry
