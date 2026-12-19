import AxialAxes

/-! Equal sides make the axes perpendicular. Equality of their length
rates gives the differentiated orthogonality condition. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {t : Edge} {S : Set Snapshot} {r : Snapshot}

lemma edge (q : Point) (i) : sides q i=edgeAt q i := by
  cases i
  · exact funext fun j => (at_x q j).symm
  · exact funext fun j => (at_y q j).symm
  rw [at_z]
  exact congrArg₂ (·+·) (funext fun j => (at_x q j).symm)
    (funext fun j => (at_y q j).symm)

lemma length (q : Point) (i) : RealPhase.dist q i ^ 2=sides q i ⋆₃ sides q i := by
  rw [edge,pow_two,dist_sq,square_at]

lemma bisector {q : Point}
    (a : RealPhase.dist q (left t)=RealPhase.dist q (right t)) : B t q ⋆₃ H t q=0 := by
  have b := congrArg (· ^ 2) a
  rw [length,length] at b
  cases t <;> simp only [left,right,B,H,sides,add_dot,dot_add,dot_sub,
    dot_comm (q ∘ Sum.inr) (q ∘ Sum.inl)] at b ⊢
  · linear_combination -b
  · linear_combination -b
  linear_combination b

lemma change (p : Radial.radial r (left t)=Radial.radial r (right t)) :
    B t r.2.pair ⋆₃ H t r.1.pair+B t r.1.pair ⋆₃ H t r.2.pair=0 := by
  rw [Radial.radial,Radial.radial,←edge,←edge,←edge,←edge] at p
  rw [dot_comm (B _ r.2.pair)]
  cases t <;> simp only [left,right,B,H,sides,add_dot,dot_add,sub_dot,dot_sub] at p ⊢
  · linear_combination -2*p
  · linear_combination -2*p
  linear_combination 2*p

lemma noncollinear (n : area r≠0) (t : Edge) : B t r.1.pair ×₃ H t r.1.pair≠0 := by
  have v : (r.1.pair ∘ Sum.inl) ×₃ (r.1.pair ∘ Sum.inr)≠0 := n
  intro k
  apply v
  funext i
  have q := congrFun k i
  have a (x y : V ℝ) : (x ×₃ (-y))= -(x ×₃ y) := by
    rw [←neg_one_smul ℝ y,cross_scaled,neg_one_smul]
  cases t <;> simp only [B,H,sides,sub_eq_add_neg,cross_sum,sum_cross,a,cross_self,
    cross_flip (r.1.pair ∘ Sum.inr) (r.1.pair ∘ Sum.inl),Pi.add_apply,Pi.neg_apply,
    Pi.zero_apply] at q ⊢
  · linear_combination q/2
  · linear_combination -q/2
  linear_combination -q/2

lemma both (n : area r≠0) (t : Edge) (b : Bool) : axis t b r.1.pair≠0 := by
  have v := noncollinear n t
  cases b
  · intro e
    exact v (by rw [show B t r.1.pair=0 from e,zero_cross])
  intro e
  exact v (by rw [show H t r.1.pair=0 from e,cross_zero])

end
end Three.Axial
