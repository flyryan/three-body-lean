module

public import LineNormal.Census

@[expose] public section
noncomputable section
namespace LineNormal
open scoped Matrix Classical
open Four Tilt Horizon Strait Set Filter Topology Beam
open LineGuard EqualStep
variable {m : Label → ℝ} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : V ℝ} {α β γ u v ν σ p δ t : ℝ}


open LineCensus
variable {G : ℝ}

lemma effective (g : 0<G) (n : ¬Paired m) : ¬Paired (fun i=>G*m i) := by
  simpa only [Paired,mul_right_inj' g.ne'] using n

/-- The choice of the finite family depends only on the four masses and
gravity. No gap ratios, angles, offsets or velocity scale are prescribed. -/
theorem at_most (g : 0<G) (p : ∀ i,0<m i) (n : ¬Paired m) :
    ∃ L : Finset PathPair, L.card≤96 ∧ ∀ {I Q V₀ U B β},
      Separate (fun i=>G*m i) I Q V₀ U →
      (∀ᶠ t in atTop,leanOn (Q t)) → ¬Plane I Q →
      Gives (fun i=>G*m i) Q U B → Slope U B β → β≠0 →
      4*β^2=1 ∧ Covers L Q V₀ := by
  obtain ⟨L,c,f⟩:=collect (fun i=>mul_pos g (p i)) (effective g n)
  refine ⟨L,c,?_⟩
  intro I Q V₀ U B β s l np b r j
  refine ⟨?_,f ⟨s,b,l,np,_,r,j⟩⟩
  by_contra a
  exact n (LineBridge.actual g p s l np b r j a).1

/-- Begin with the ordinary equations and eventual coplanarity. The
competing possibilities are a fixed plane, zero shear or one of at most
96 motion types at half shear. Neither exceptional case is asserted to occur. -/
theorem alternatives (g : 0<G) (p : ∀ i,0<m i) (n : ¬Paired m) :
    ∃ L : Finset PathPair, L.card≤96 ∧ ∀ {I Q V₀ U},
      Separate (fun i=>G*m i) I Q V₀ U →
      (∀ᶠ t in atTop,leanOn (Q t)) → Straight U →
      Plane I Q ∨ ∃ B, Gives (fun i=>G*m i) Q U B ∧
        (Slope U B 0 ∨ (∃ β,Slope U B β ∧ 4*β^2=1) ∧ Covers L Q V₀) := by
  obtain ⟨L,c,f⟩:=at_most g p n
  refine ⟨L,c,?_⟩
  intro I Q V₀ U s l r
  apply or_iff_not_imp_left.mpr
  intro np
  obtain ⟨B,b⟩:=s.constant
  have ind : ¬Beam.Independent (fun i=>G*m i) U :=
    fun d=>n (two_pairs s.away r (Compass.required g p s l np d))
  unfold Beam.Independent at ind
  obtain ⟨μ,h⟩:=not_not.mp ind
  obtain ⟨β,z⟩:=Firth.normalize s b l (μ:=μ) h np 0 r
  refine ⟨B,b,?_⟩
  by_cases j : β=0
  · exact Or.inl (j ▸ z)
  have q:=f s l np b z j
  exact .inr ⟨⟨_,z,q.1⟩,q.2⟩

end LineNormal
