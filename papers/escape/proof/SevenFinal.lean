import SevenDensity

/-! The seven numbers can be chosen among the twelve relative positions and velocities. -/
namespace Three.Seven
noncomputable section
open Symmetry RealPhase RealPhase.Data _root_.Three.SixField
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}
  {Q : Ideal Phase} {n : ℕ} {r : Snapshot}
  {ι : Type} {v : ι → Phase} {y : ι → ℝ}


open MvPolynomial

def coord (i : Idx ⊕ Idx) := cartIn (X i)

lemma cart (f : ι → Idx ⊕ Idx) :
    Radial.Ordinary (coord ∘ f) ∧ measured m h ℓ (coord ∘ f) := by
  refine ⟨fun i => ⟨X (f i),rfl⟩,?_⟩
  intro η δ D _ _ a i
  simp only [Function.comp_apply,coord]
  cases f i with
  | inl j => rw [cart_v,a.fixed_v]
  | inr j => rw [cart_q,position_fixed a]

lemma actual (f : ι → Idx ⊕ Idx) (k : m.Valid r) :
    observe (relative r) ∘ (coord ∘ f)=cartVars r ∘ f := by
  funext i
  rw [Function.comp_apply,Function.comp_apply,coord,←RingHom.comp_apply,read_cart k,eval_X]
  rfl

theorem launch (u : ℓ≠0) (q : r∈m.shell h ℓ)
    (f : Fin 7 → Idx ⊕ Idx)
    (k : AlgebraicIndependent (base m h ℓ) (cartVars r ∘ f)) :
    Trace.hull m r=m.shell h ℓ := by
  obtain ⟨a,w⟩ := cart (m:=m) (h:=h) (ℓ:=ℓ) f
  exact full a w (by simp) q u ((actual f q.1).symm ▸ k)

theorem ordinary {I : Set ℝ} {p z : ℝ → Triple} {s : ℝ}
    (u : ℓ≠0) (c : m.CartesianMotion I p z) (j : s∈I)
    (q : (p s,z s)∈m.shell h ℓ) (f : Fin 7 → Idx ⊕ Idx)
    (k : AlgebraicIndependent (base m h ℓ) (cartVars (p s,z s) ∘ f)) :
    cartEquations (Trace.arc I p z) = cartEquations (m.shell h ℓ) := by
  rw [(Trace.same_equations c j).1,launch u q f k]

end
end Three.Seven
