import FrameScaleSides

/-! Reduction from the unscaled commutator equations. -/
namespace Three.FrameScale
noncomputable section
open Three.FrameJet _root_.Three.ContactCode
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x C s c z r A b h w : K} {X Y T D : K → K} {L : Subfield K}


theorem system (u : Normal L x C s A b h X Y T) (p : 0<x) :
    FrameJet.System x C s A b h (hor x X) (hor x Y) (spin x T) :=
  ⟨hor_law u.dX _,hor_law u.dY _,spin_law u.dT _,massX u,slopeX u,heightX u,firstX u,
    massY u,slopeY u,heightY u,secondY u p,massT u,heightT u,sideY u,sideX u,
    across u u.basicC,left u u.basicC,right u u.basicC,left u u.basicS,right u u.basicS,
    right u (memberB u p),left u (memberA u),right u (memberA u),
    left u (memberH u),right u (memberH u)⟩

theorem reduced (u : Chart L x C s c z r X Y T) (p : 0<x) :
    z=C*s ∧ r=C*(c+s^2) ∧ ((s=0 ∧ c=0) ∨ (s≠0 ∧ c=1)) := by
  let A := c-1
  let b := (z-C*s)/(x+1)
  let h := r-C*(c+s^2)
  have ac : A+1=c := sub_add_cancel c 1
  have bz : C*s+(x+1)*b=z := by
    dsimp only [b]
    rw [mul_div_cancel₀ _ (show x+1≠0 by positivity)]
    ring
  have hr : C*(1+A+s^2)+h=r := by
    rw [add_comm (1:K) A,ac]
    dsimp only [h]
    ring
  have v : Normal L x C s A b h X Y T := by
    unfold Normal
    rw [ac,bz,hr]
    exact u
  have f := system v p
  obtain ⟨y,w,_⟩ := FrameJet.alternatives f p
  refine ⟨by rw [y,mul_zero,add_zero] at bz;exact bz.symm,sub_eq_zero.mp w,?_⟩
  by_cases n : s=0
  · left
    have a := (FrameJet.exceptional f p n).1
    exact ⟨n,by linear_combination a - ac⟩
  exact Or.inr ⟨n,sub_eq_zero.mp (FrameJet.rigid f p n).1⟩

end
end Three.FrameScale
