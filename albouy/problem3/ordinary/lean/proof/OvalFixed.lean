import OvalMix

/-! An exact equivalence at every position of a family with two fixed axes, including all zero-height and zero-speed states. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q u v : Triple}


open MvPolynomial
variable {w : Bool → V ℝ}

lemma axesOf (s : S ⊆ m.shell h ℓ) (f : FixedAxes m S t w) : Axes t S := by
  have k : ∃ x∈S, Axial.axis t true x.1.pair≠0 := by
    by_contra! g
    apply f.active true
    funext i
    have z : Axial.axis t true X i∈positionEquations S := by
      intro x j
      have y := hom (eval x.1.pair) t true X
      rw [show eval x.1.pair ∘ (X : Idx → R)=x.1.pair from funext eval_X,g x j] at y
      exact congrFun y i
    have p := f.whole _ z 1 1
    have e : eval (spanOf t w 1 1) ∘ Axial.axis t true X=w true := by
      rw [hom,show eval (spanOf t w 1 1) ∘ (X : Idx → R)=spanOf t w 1 1 from funext eval_X,
        spanOf,one_smul,one_smul,arranged]
    exact (congrFun e i).symm.trans p
  obtain ⟨x,j,l⟩ := k
  refine ⟨⟨x,j,?_⟩,?_⟩
  · rintro (_|_)
    · exact base_ne (s j).1 t
    exact l
  intro r a i
  obtain ⟨k,g⟩ := f.locations r a i
  obtain ⟨b,d⟩ := f.rates r a i
  rw [g,d,scaled_cross,cross_scaled,cross_self,smul_zero,smul_zero]

lemma same (a : (q,u)∈m.shell h ℓ) (b : (q,v)∈m.shell h ℓ) :
    m.kinetic v=m.kinetic u :=
  sub_left_inj.mp (show m.kinetic v-m.potential q=m.kinetic u-m.potential q from
    b.2.1.trans a.2.1.symm)

theorem onFixed (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (f : FixedAxes m S t w) (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S)
    (i : (q,u)∈S) :
    (q,v)∈S ↔ m.Centered v ∧ m.kinetic v=m.kinetic u ∧ Along t w v.pair := by
  refine ⟨fun e => ⟨(s e).1.2.2,same (s i) (s e),f.rates _ e⟩,?_⟩
  rintro ⟨a,k,g⟩
  exact replace s p (axesOf s f) n c i (pinned_reach s f.locations i g) a k

end
end Three.Oval
