import WindowMix

/-! The common leading coefficient works on every state with the same differential ideal. -/
namespace Three.Window
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Trace
variable {A B : Type} [CommRing A] [Field B] {D : A → A} {ψ : A →+* B} {J : Ideal A}
  {ι σ : Type} [Fintype ι] [Fintype σ] {n s : ℕ} {f x : A}


variable {g : ℝ →+* A} {F : ι → A}

def sufficient (D : A → A) (ψ : A →+* B) (g : ℝ →+* A)
    (F : ι → A) (J : Ideal A) (n : ℕ) :=
  ∀ u, quiet D ψ n (blend g F u) ↔ blend g F u ∈ J

theorem polynomial (d : Law D) (z : ∀ t, D (g t)=0)
    (p : J.IsPrime) (F : ι → A) (count : Fintype.card ι ≤ n) :
    ∃ b : A, b∉J ∧ ∀ ψ : A →+* B, J=core d (RingHom.ker ψ) → ψ b≠0 →
      sufficient D ψ g F J n := by
  obtain ⟨a,k,u,v,w⟩ := equation p D F count
  refine ⟨a k,u,?_⟩
  intro ψ j b t
  constructor
  · have h := mix d g z a w t
    rw [j] at h ⊢
    exact infer d b v h
  rw [j]
  exact fun h i _ => h i

lemma nested (v : s≤n) (d : Law D) (j : J=core d (RingHom.ker ψ))
    (e : sufficient D ψ g F J s) : sufficient D ψ g F J n := by
  intro u
  constructor
  · exact fun h => (e u).mp (fun i k => h i (by omega))
  rw [j]
  exact fun h i _ => h i

end
end Three.Window
