import StretchCount

/-! If the algebraic hull has an active altitude, some actual time has one too. -/
namespace Three.RealPhase.Data.Trace
noncomputable section
open Restriction Ruler Stretch Axial
variable {m : Data} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}
  (c : m.CartesianMotion I p v) (j : s∈I)
include c j


open MvPolynomial

lemma sample_axes {t : Edge} (y : Axes t (hull m (p s,v s))) :
    ∃ r∈hull m (p s,v s), (∀ l, Axial.axis t l r.1.pair≠0) ∧
      equationsOf (hull m (p s,v s))=Trace.ideal m r := by
  have b : ∃ a∈I, Axial.axis t true (p a).pair≠0 := by
    by_contra! n
    obtain ⟨r,i,g⟩ := y.witness
    apply g true
    have u (q : Point) : eval q ∘ Axial.axis t true X=Axial.axis t true q := by
      rw [hom,show eval q ∘ (X : Idx → R)=q from funext eval_X]
    funext l
    have f : Axial.axis t true X l∈positionEquations (arc I p v) := by
      rintro _ ⟨a,k,rfl⟩
      exact congrFun ((u (p a).pair).trans (n a k)) l
    rw [(same_equations c j).2] at f
    exact (congrFun (u r.1.pair) l).symm.trans (f r i)
  obtain ⟨a,l,n⟩ := b
  refine ⟨_,contains_arc c j (holds l),?_,?_⟩
  · rintro (_|_)
    · exact base_ne (valid c _ (holds l)) t
    exact n
  rw [equations (valid c _ (holds j)),←exact_ideal c j,exact_ideal c l]

theorem sample_both {t : Edge} (y : Axes t (hull m (p s,v s)))
    (e : Scales t (hull m (p s,v s))) :
    let T := hull m (p s,v s)
    ∃ w, (∀ l, w l≠0) ∧ pinned t w T ∧ fills t w T ∧
      (∀ r∈T, Along t w r.2.pair) ∧
      (Straight T → w false ×₃ w true=0) ∧ (Match m t T → w false ⋆₃ w true=0) := by
  obtain ⟨r,i,n,k⟩ := sample_axes c j y
  have v : ∀ x∈hull m (p s,v s), m.Valid x := fun _ h => h.1
  have a := y.pinned v i k n
  refine ⟨_,n,a,(fun f l => e f l r i),fun _ l =>
      a.speeds n v (invariant_set v (persistent m _)) l,fun z => ?_,fun u => ?_⟩
  · exact Axial.aligned (z _ i) t
  exact bisector (u.dist r i)

end
end Three.RealPhase.Data.Trace
