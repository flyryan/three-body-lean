import RayEntryFinal

/-! Cycle the labels to put the middle velocity second. The orientation of the line is free. -/
namespace Three.RayCycle
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RealPhase.Data.Restriction CycleMass
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {u₀ : Triple} {z : ℝ}

def target (m : Data) (v : Point) :=
  Apart v ∧ pole v=0 ∧ ¬∃ a : ℝ, PathForce.A m v=a • v

def forward (v : Point) := 0 < edgeAt v .x ⋆₃ edgeAt v .y

theorem order (p : Apart v) (h : pole v=0) :
    forward v ∨ forward (CycleTips.move v) ∨ forward (CycleTips.move (CycleTips.move v)) := by
  have a (i : Edge) : edgeAt v i≠0 := (length_pos_iff _).mp (p i)
  obtain ⟨t,j⟩:=tilt_real (a .x) h
  have u : t≠0 := by
    intro k
    exact a .y (by rw [j,k,zero_smul])
  have k : edgeAt v .z=(1+t) • edgeAt v .x := by rw [at_z,j,add_smul,one_smul]
  have f : 1+t≠0 := by
    intro r
    exact a .z (by rw [k,r,zero_smul])
  have w:=norm_positive (a .x)
  rcases u.lt_or_gt with i|i
  · right
    rcases f.lt_or_gt with l|l
    · right
      rw [forward,CycleTips.first,CycleTips.second,CycleTips.second,CycleTips.third,
        neg_neg,k,←neg_smul,mul_dot]
      exact mul_pos (neg_pos.mpr l) w
    left
    rw [forward,CycleTips.first,CycleTips.second,j,k,←neg_smul,mul_dot,dot_mul]
    exact mul_pos_of_neg_of_neg i (mul_neg_of_neg_of_pos (neg_neg_of_pos l) w)
  left
  rw [forward,j,dot_mul]
  exact mul_pos i w

end
end Three.RayCycle
