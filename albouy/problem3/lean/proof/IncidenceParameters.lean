import IncidenceProbe

/-! Add six free parameters to any prime prescribed normal and specialize both pieces together. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {K : Ideal Normals} {E : Type} [Field E] {c : ℝ →+* E} {N A B : V E}


open Place Oval

structure Free (K : Ideal Normals) (c : ℝ →+* E) (N A B : V E) : Prop where
  kernel : RingHom.ker (eval₂Hom c N)=K
  atPoint : ∀ n : V ℝ, K≤RingHom.ker (eval n) → ∀ a b : V ℝ,
    ∃ z : Link c (RingHom.id ℝ), z.vec N n ∧ z.vec A a ∧ z.vec B b

lemma specialize {T : Type} [CommRing T] (j : Normals →+* T)
    (a b : V T) (ι : T →+* E) (i : Function.Injective ι) (ψ : T →+* ℝ)
    (n x y : V ℝ) (w : ψ.comp j=eval n) (u : ψ ∘ a=x) (v : ψ ∘ b=y) :
    ∃ z : Link ((ι.comp j).comp C) (RingHom.id ℝ),
      z.vec ((ι.comp j) ∘ X) n ∧ z.vec (ι ∘ a) x ∧ z.vec (ι ∘ b) y := by
  have d : RingHom.ker ι≤RingHom.ker ψ := by
    intro t h
    rw [RingHom.mem_ker,←map_zero ι] at h
    rw [RingHom.mem_ker,i h,map_zero]
  have e (t : Normals) : Share ι ψ (ι (j t)) (eval n t) := by
    rw [←w]
    exact Share.common ι ψ (j t)
  have l (r : ℝ) : Share ι ψ (((ι.comp j).comp C) r) ((RingHom.id ℝ) r) := by
    have f := e (C r)
    rw [eval_C] at f
    exact f
  refine ⟨Link.ofShare d l,?_,?_,?_⟩
  · intro k
    have g := e (X k)
    rw [eval_X] at g
    exact g
  · rw [←u]
    exact fun k => Share.common ι ψ (a k)
  rw [←v]
  exact fun k => Share.common ι ψ (b k)

end
end Three.Incidence
