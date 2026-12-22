import PhaseCutAccess

/-! Outside the strict regimes the only possible wrong sign occurs at the unique optimum. -/
namespace Three.PhaseCut
noncomputable section
open PhasePrice PhaseSpectrum PhaseMinimum PhaseWindow
variable {a b c d J x y k h A R δ u v : ℝ}


theorem signs (q : 0<d) (j : 0<J) (v : Fits c d J h x y)
    (n : ¬openSign c d J h) :
    (0<x ∧ 0<y) ∨ (edge c d J h ∧ x= -opt (d-c) J ∧ y=opt (d-c) J ∧
      J*x^2=h+c*x+d*y) := by
  obtain ⟨a,b,p,u⟩:=v
  have f:h≤floorEnergy c J:=le_of_not_gt fun s=>n (.inl s)
  have z:0<y:=by
    rcases lt_or_gt_of_ne b with m|m
    · have w:=lower j c x
      linarith only [w,u,f,mul_neg_of_pos_of_neg q m]
    exact m
  rcases lt_or_gt_of_ne a with r|r
  · right
    rw [abs_of_neg r,abs_of_pos z] at p
    have g:0< -x:=neg_pos.mpr r
    have yx:=mul_le_mul_of_nonneg_left p q.le
    have t:c<d:=by
      by_contra! k
      have s:=mul_le_mul_of_nonneg_right k g.le
      have e:floorEnergy c J≤0:=by
        unfold floorEnergy
        exact neg_nonpos.mpr (by positivity)
      linarith only [u,f,s,yx,e,mul_pos j (sq_pos_of_ne_zero a)]
    have l:J*(-x)^2-(d-c)*(-x)≤h:=by linarith only [u,yx]
    have h':h=floorEnergy (d-c) J:=le_antisymm
      (le_of_not_gt fun b=>n (.inr ⟨t,b⟩)) ((lower j _ _).trans l)
    have m: -x=opt (d-c) J:=unique j (l.trans h'.le)
    have k:J*(-x)^2=h+(d-c)*(-x):=by rw [m,h',best j]
    have w:y= -x:=le_antisymm p ((mul_le_mul_iff_right₀ q).mp (by linarith only [k,u]))
    refine ⟨⟨f,t,h'⟩,neg_eq_iff_eq_neg.mp m,w.trans m,?_⟩
    rw [w];linarith only [k]
  exact .inl ⟨r,z⟩

theorem positive (q : 0<d) (j : 0<J) (v : Fits c d J h x y) (n : sealed c d J h) :
    0<x ∧ 0<y := by
  have z:¬openSign c d J h:=by
    rintro (k|⟨k,g⟩)
    · exact (not_lt.mpr n.1) k
    exact n.2.elim (fun a=>not_lt.mpr a k) (fun a=>not_lt.mpr a.le g)
  rcases signs q j v z with u|⟨k,_⟩
  · exact u
  exact (n.2.elim (fun a=>not_lt.mpr a k.2.1) (fun a=>a.ne k.2.2)).elim

end
end Three.PhaseCut
