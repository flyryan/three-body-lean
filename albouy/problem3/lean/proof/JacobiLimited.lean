import JacobiMass

/-! Differentiate a relation of minimal degree on three measurements. It need
only hold at the point represented by the field. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] {c : ℝ →+* E} {r x : V E}

open RealPhase.Data RealPhase.Data.Restriction MvPolynomial

def Dependent (c : ℝ →+* E) (r : V E) :=
  ∃ f : Normals, f≠0 ∧ eval₂Hom c r f=0

lemma limited (t : Dependent c r) : Limited c r := by
  let φ := eval₂Hom c r
  obtain ⟨u,n,h⟩ := t
  have b : ∀ a, C a∈RingHom.ker φ → a=0 := by
    intro a e
    rw [RingHom.mem_ker,show φ=eval₂Hom c r from rfl,eval₂Hom_C] at e
    exact (map_eq_zero_iff c c.injective).mp e
  obtain ⟨f,v,i,k⟩ := Directions.regular_eq (RingHom.ker φ) b
    ⟨u,RingHom.mem_ker.mpr h,n⟩
  let y := φ ∘ Directions.grad f
  have d (A) (a : Delta c A) : (A ∘ r) ⋆₃ y=0 := by
    have g : Rule φ (A ∘ φ) := by
      constructor
      · intro p q;rw [Function.comp_apply,map_add,a.law.add];rfl
      · intro p q;rw [Function.comp_apply,map_mul,prodD a.law];rfl
    have e : ∀ p, (A ∘ φ) (C p)=0 := by
      intro p
      rw [Function.comp_apply,show φ=eval₂Hom c r from rfl,eval₂Hom_C,a.fixed]
    have s : A ∘ φ ∘ X=A ∘ r := by
      funext j
      simp only [φ,Function.comp_apply,eval₂Hom_X']
    change ((A ∘ φ) ∘ X)=A ∘ r at s
    rw [←s,show y=φ ∘ Directions.grad f from rfl,←Directions.chain g e,
      Function.comp_apply,RingHom.mem_ker.mp v,a.law.zero]
  intro A B T a g j
  by_contra l
  exact k (RingHom.mem_ker.mpr (congrFun (perp_zero l (d _ a) (d _ g) (d _ j)) i))

end
end Three.Jacobi
