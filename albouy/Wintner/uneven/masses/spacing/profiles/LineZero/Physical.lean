module

public import LineZero.Census

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open EqualStep Tilt Horizon Set Filter Topology LinePencil
variable {I : Set ℝ} {Q V₀ : ℝ→Four.Row Label ℝ} {U B : Four.Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ ν σ p δ : ℝ}


open LineCensus
variable {G : ℝ}

/-- At zero shear the columns of the radial speeds and the transverse
offsets have at most 36 joint shapes. The two scale factors of a picture
remain independent in this statement. -/
theorem at_most (g : 0<G) (p : ∀ i,0<m i) (n : ¬Paired m) :
    ∃ H : Finset Picture, H.card≤36 ∧ ∀ {I Q V₀ U B},
      Separate (fun i=>G*m i) I Q V₀ U →
      (∀ᶠ t in atTop,leanOn (Q t)) → ¬Plane I Q →
      Gives (fun i=>G*m i) Q U B → Slope U B 0 → Covers H U B := by
  obtain ⟨H,c,f⟩:=collect (fun i=>mul_pos g (p i)) (LineNormal.effective g n)
  exact ⟨H,c,fun s l np b r=>f ⟨s,b,l,np,r⟩⟩

/-- From the Newton equations with eventually coplanar positions and
distinct collinear limiting velocities. The 36 bound is on pairs of
columns. The 96 bound is on actual motions modulo equivalence. -/
theorem alternatives (g : 0<G) (p : ∀ i,0<m i) (n : ¬Paired m) :
    ∃ H : Finset Picture, ∃ L : Finset LineNormal.PathPair, H.card≤36 ∧ L.card≤96 ∧
      ∀ {I Q V₀ U}, Separate (fun i=>G*m i) I Q V₀ U →
        (∀ᶠ t in atTop,leanOn (Q t)) → Straight U →
        Plane I Q ∨ ∃ B, Gives (fun i=>G*m i) Q U B ∧
          ((Slope U B 0 ∧ Covers H U B) ∨
            (∃ β,Slope U B β ∧ 4*β^2=1) ∧ LineNormal.Covers L Q V₀) := by
  obtain ⟨H,w,f⟩:=at_most g p n
  obtain ⟨L,j,a⟩:=LineNormal.alternatives g p n
  refine ⟨H,L,w,j,?_⟩
  intro I Q V₀ U s h q
  apply or_iff_not_imp_left.mpr
  intro u
  obtain ⟨B,b,t⟩:=(a s h q).resolve_left u
  exact ⟨B,b,t.imp_left (fun k=>⟨k,f s h u b k⟩)⟩

end LineZero
