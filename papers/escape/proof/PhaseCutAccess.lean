import PhaseCutCosts

/-! Strictly attainable wrong energies from either strict inequality. -/
namespace Three.PhaseCut
noncomputable section
open PhasePrice PhaseSpectrum PhaseMinimum PhaseWindow
variable {a b c d J x y k h A R δ u v : ℝ}


lemma offer (p : 0<c) (q : 0<d) (j : 0<J) (a : floorEnergy c J<h) :
    ∃ x y, Leak c d J h x y := by
  let x:=opt c J
  let z:=(h-floorEnergy c J)/2/d
  let y:=min x z
  have r:0<x:=opt_pos p j
  have t:0<z:=div_pos (half_pos (sub_pos.mpr a)) q
  have s:0<y:=lt_min r t
  have u:y≤x:=min_le_left _ _
  have v:y*d≤(h-floorEnergy c J)/2:=(le_div_iff₀ q).mp (min_le_right x z)
  have b:J*x^2<h+c*x+d*(-y):=by
    rw [show J*x^2=floorEnergy c J+c*x from best j c]
    linarith only [v,a]
  refine ⟨x,-y,⟨r.ne',neg_ne_zero.mpr s.ne',?_,b.le⟩,?_,b⟩
  · rwa [abs_neg,abs_of_pos s,abs_of_pos r]
  rw [level,abs_neg,abs_of_pos s,abs_of_pos r]
  linarith only [mul_pos q s]

lemma flip (p : 0<c) (j : 0<J) (q : c<d) (a : floorEnergy (d-c) J<h) :
    ∃ x y, Leak c d J h x y := by
  let x:=opt (d-c) J
  have r:0<x:=opt_pos (sub_pos.mpr q) j
  have b:J*(-x)^2<h+c*(-x)+d*x:=by
    rw [neg_sq,show J*x^2=floorEnergy (d-c) J+(d-c)*x from best j _]
    linarith only [a]
  refine ⟨-x,x,⟨neg_ne_zero.mpr r.ne',r.ne',by rw [abs_neg],b.le⟩,?_,b⟩
  rw [level,abs_neg,abs_of_pos r]
  linarith only [mul_pos p r]

theorem leak (p : 0<c) (q : 0<d) (j : 0<J) (a : openSign c d J h) :
    ∃ x y, Leak c d J h x y :=
  a.elim (offer p q j) (fun v=>flip p j v.1 v.2)

end
end Three.PhaseCut
