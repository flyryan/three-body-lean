import RateDateFinal

/-! A straight path through a rigidly rotating state never collides when the three velocities are distinct. -/
namespace Three.RateShoot
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap RateRigid ExitPlane PathForce TailKernel TailChart TailFlight TailPair LaunchChart
variable {m : Data} {q v b : Point} {x : State} {d g : ℝ} {H : Track}


def turns (q v : Point) (n : V ℝ) := ∀ e,edgeAt v e=edgeAt q e ×₃ n

lemma clear {n : V ℝ} (h : turns q v n) (a : Apart v) : Clear (q,v) := by
  refine ⟨a,fun s e=>?_⟩
  change len (edgeAt (q+s • v) e)≠0
  rw [length_pos_iff,edge_add,edge_smul]
  have nx : edgeAt q e≠0 := by
    intro u
    apply (length_pos_iff _).mp (a e)
    rw [h e,u,zero_cross]
  intro b
  have r:=congrArg (· ⋆₃ edgeAt q e) b
  rw [add_dot,mul_dot,h e,cross_dot_l,mul_zero,add_zero,zero_dot] at r
  exact (norm_positive nx).ne' r

lemma instant_at {n : V ℝ} (h : turns q v n) (k : d≠0)
    {Q V : Triple} (x : Q.pair=d • q) (y : V.pair=v) : instant Q V := by
  refine ⟨d⁻¹ • n,?_,?_⟩
  · rw [←Q.ex,←V.ex,x,y,h .x,edge_smul,cross_scaled,scaled_cross,inv_smul_smul₀ k]
  rw [←Q.ey,←V.ey,x,y,h .y,edge_smul,cross_scaled,scaled_cross,inv_smul_smul₀ k]

end
end Three.RateShoot
