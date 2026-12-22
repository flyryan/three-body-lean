import SampleTermFinal

/-! Represent a unary operation by one real equation with one auxiliary witness. -/
namespace Three.SampleTerm
noncomputable section
open MvPolynomial Filter Topology Set SampleSwap SampleLimit SampleTerm
variable {ι κ ν : Type} {f g : Signal ι}


theorem adjoin (a : Term f) (u : ℝ → ℝ)
    (Q : ℝ → ℝ → ℝ → ℝ)
    (L : ∀ j : Type, Equation j → Equation j → Equation j → Equation j)
    (e : ∀ (j : Type) s t (x : j → ℝ) v y w,
      val s t x (L j v y w) = Q (val s t x v) (val s t x y) (val s t x w))
    (h : ∀ x y : ℝ, (∃ w, Q x y w = 0) ↔ y = u x) :
    Term (fun s t x => u (f s t x)) := by
  obtain ⟨K,k,p,z,r⟩ := a
  let j : K → K ⊕ Bool := Sum.inl
  let Y : Equation (ι ⊕ (K ⊕ Bool)) := X (.inr (.inr true))
  let W : Equation (ι ⊕ (K ⊕ Bool)) := X (.inr (.inr false))
  let F := (SampleTerm.lift j p)^2 + (L _ (SampleTerm.lift j z) Y W)^2
  have ev (s t : ℝ) (x : ι → ℝ) (w : K ⊕ Bool → ℝ) :
      val s t (Sum.elim x w) F = 0 ↔
        val s t (Sum.elim x (w ∘ j)) p = 0 ∧
        Q (val s t (Sum.elim x (w ∘ j)) z) (w (.inr true)) (w (.inr false)) = 0 := by
    dsimp only [F,Y,W]
    rw [map_add,map_pow,map_pow,project,e,project,coord,coord,sqs]
    rfl
  refine ⟨K ⊕ Bool,inferInstance,F,Y,⟨?_,?_⟩⟩
  · intro s t x
    obtain ⟨w,d⟩ := r.feasible s t x
    obtain ⟨c,l⟩ := (h (f s t x) _).mpr rfl
    let y : Bool → ℝ := fun b => if b then u (f s t x) else c
    refine ⟨Sum.elim w y,(ev ..).mpr ⟨d,?_⟩⟩
    change Q (val s t (Sum.elim x w) z) (u (f s t x)) c = 0
    rw [r.sound d]
    exact l
  intro s t x w d
  obtain ⟨b,c⟩ := (ev ..).mp d
  rw [r.sound b] at c
  rw [show Y = X (.inr (.inr true)) from rfl,coord]
  exact (h _ _).mp ⟨_,c⟩

end
end Three.SampleTerm
