import PhaseCutSign

/-! The boundary case realizes precisely the reflected base at its optimum. -/
namespace Three.PhaseCut
noncomputable section
open PhasePrice PhaseSpectrum PhaseMinimum PhaseWindow
variable {a b c d J x y k h A R δ u v : ℝ}


theorem margin (g : edge c d J h) : ¬openSign c d J h := by
  rintro (r|⟨_,r⟩)
  · exact (not_lt.mpr g.1) r
  exact r.ne g.2.2.symm

theorem boundary (j : 0<J) (g : edge c d J h) :
    Fits c d J h (-(opt (d-c) J)) (opt (d-c) J) := by
  have b:=opt_pos (sub_pos.mpr g.2.1) j
  refine ⟨neg_ne_zero.mpr b.ne',b.ne',by rw [abs_neg],?_⟩
  rw [g.2.2,neg_sq,best j]
  right
  ring

theorem condition (p : 0<c) (q : 0<d) (j : 0<J) :
    (∀ x y,Fits c d J h x y → 0<x ∧ 0<y) ↔ sealed c d J h := by
  refine ⟨fun h₀=>?_,fun b _ _ g=>positive q j g b⟩
  rcases trichotomy c d J h with a|b|k
  · obtain ⟨x,y,i,s,_⟩:=leak p q j a
    obtain ⟨u,v⟩:=h₀ x y i
    rw [level,abs_of_pos u,abs_of_pos v] at s
    linarith
  · exact b
  exact ((not_lt.mpr (neg_nonpos.mpr (opt_pos (sub_pos.mpr k.2.1) j).le))
    (h₀ _ _ (boundary j k)).1).elim

theorem ratio (p : 0<c) (j : 0<J) :
    edge c d J h ↔ 2*c≤d ∧ h=floorEnergy (d-c) J := by
  have g:0<4*J:=by positivity
  constructor
  · rintro ⟨a,b,rfl⟩
    rw [floorEnergy,floorEnergy,neg_le_neg_iff,div_le_div_iff_of_pos_right g] at a
    have r:=sq_le_sq₀ p.le (sub_pos.mpr b).le
    exact ⟨by linarith only [r.mp a],rfl⟩
  rintro ⟨v,rfl⟩
  have a:c≤d-c:=by linarith only [v]
  refine ⟨?_,by linarith,rfl⟩
  rw [floorEnergy,floorEnergy,neg_le_neg_iff,div_le_div_iff_of_pos_right g]
  exact (sq_le_sq₀ p.le (p.le.trans a)).mpr a

end
end Three.PhaseCut
