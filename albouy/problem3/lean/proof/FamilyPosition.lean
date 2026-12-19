import FamilyRank

/-! A spin which changes the position ideal drops its height by
exactly one. This applies even when the ideal also contains velocity
equations or the angular momentum is nonzero. -/
namespace Three.RealPhase.Data.Family.Pos
noncomputable section
open Symmetry Restriction MvPolynomial
variable {ω : V ℝ} {D : Phase → Phase} {m : Data} {S T : Set Snapshot}
    {h : ℝ} {ℓ : V ℝ}

lemma anchor (w : ¬Maintains (turn ω) (positionEquations S)) :
    ∃ x∈cols, ((C ∘ ω) ×₃ x) ⋆₃ ((C ∘ ω) ×₃ x)∉positionEquations S := by
  by_contra! b
  apply w
  intro f _ r k
  let φ := eval r.1.pair
  apply determines (φ:=φ) ((law ω).post φ)
    (fun t => by rw [Function.comp_apply,const,map_zero]) _ f
  intro y t
  have n := b y t r k
  rw [map_dot] at n
  change φ ∘ (turn ω ∘ y)=0
  rw [turns ω t]
  exact Classical.byContradiction fun z => (norm_positive z).ne' n

lemma parameter (w : ¬Maintains (turn ω) (positionEquations S)) :
    OneParameter (turn ω) (positionEquations S) C := by
  obtain ⟨x,i,g⟩ := anchor w
  exact ⟨law _,fun _ _ v => (model ω).transverse i (fun k => g (v k))⟩

theorem height (a : m.Spin ω D) (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (t : T ⊆ m.shell h ℓ) (f : equationsOf T=core a.change.law (equationsOf S))
    (v : positionEquations T≠positionEquations S) :
    (positionEquations S).height=(positionEquations T).height+1 := by
  have q : positionEquations T=core (law ω) (positionEquations S) := by
    rw [Tilt.proj_eq (S:=T) (m:=m) (fun _ k => (t k).1),f,projected a,
      Tilt.proj_eq (S:=S) (m:=m) (fun _ k => (s k).1)]
  rw [q] at v ⊢
  have u : ¬Maintains (turn ω) (positionEquations S) := fun g =>
    v (le_antisymm (core_le _ _) (maximal _ le_rfl g))
  exact (parameter u).height (Tilt.pos_prime s p) u

end
end Three.RealPhase.Data.Family.Pos
