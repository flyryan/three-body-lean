import TriangleFormVariation

/-! The projected prime admits all infinitesimal linear changes of position columns. -/
namespace Three.TriangleForm
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {r : Snapshot} {q : Poly ℝ}


lemma three (k : Low m h ℓ P) (p : HasPoint m P) (s : m.Invariant P) :
    Restriction.Holds (projection P) (α m) 0 (-(β m)) 0 ∧
    Restriction.Holds (projection P) 0 (-(β m)) 0 (γ m) ∧
    Restriction.Holds (projection P) (-(β m)) (α m) (γ m) (-(β m)) := by
  refine ⟨moves k p s fixed_x fixed_zero (fun i => ?_) ?_ ?_,
    moves k p s fixed_zero fixed_y (fun i => ?_) ?_ ?_,
    moves k p s fixed_y fixed_x (fun i => ?_) ?_ ?_⟩
  · change first m _∈P
    rw [first_L];exact P.zero_mem
  · intro i;simp [c11,α]
  · intro i;simp [c12,β]
  · change last m _∈P
    rw [last_L];exact P.zero_mem
  · intro i;simp [c12,β]
  · intro i;simp [c22,γ]
  · have e := m.jShift Ycol Xcol ℓ
    rw [cross_flip Ycol Xcol,add_neg_cancel] at e
    exact (show m.impulse Ycol Xcol (m.errL ℓ i)=0 from congrFun e i).symm ▸ P.zero_mem
  · intro i;simp [c11,c12,α,β];ring
  · intro i;simp [c22,c12,γ,β];ring

theorem full (k : Low m h ℓ P) (p : HasPoint m P) (s : m.Invariant P) : Restriction.All (projection P) := by
  obtain ⟨u,v,w⟩ := three k p s
  apply u.complete v w (inv_pos.mpr m.h₂).ne'
  rw [show α m*γ m-β m*β m=m.det by unfold α γ β det;ring]
  exact m.det_pos.ne'


end
end Three.TriangleForm
