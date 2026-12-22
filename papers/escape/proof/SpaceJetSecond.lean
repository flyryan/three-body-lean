import SpaceJetFirst

/-! Second derivative readings with the same projective scale. -/
namespace Three.SpaceJet
noncomputable section
open Three RatioLocal SpaceRows SpacePlace 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {C : SpaceRows.Row E}
  {α β γ θ κ φ ρ ω χ ψ σ τ δ ξ ζ η ι μ : Base V} {n m : ℕ}


structure Jet (V : ValuationSubring E) (D : E → E) (t : E) (n : ℕ)
    (x : E) (α β γ : Base V) : Prop extends First V D t n x α β where
  next : Term V t (n+1+1) (D (D x)) γ

lemma Jet.bump (h : Jet V D t n x α β γ) (k : Read V t τ) :
    Jet V D t (n+1) x (τ*α) (τ*β) (τ*γ) := ⟨h.toFirst.bump k,h.next.bump k⟩

lemma Jet.drop (h : Jet V D t n x α β γ) (d : Law D) (l : x=0) :
    α=0 ∧ β=0 ∧ γ=0 :=
  ⟨h.value.vanish l,h.rate.vanish (by rw [l,d.zero]),h.next.vanish (by rw [l,d.zero,d.zero])⟩

lemma Jet.add (h : Jet V D t n x α β γ) (k : Jet V D t n y κ φ ψ) (d : Law D) :
    Jet V D t n (x+y) (α+κ) (β+φ) (γ+ψ) := by
  refine ⟨h.toFirst.add k.toFirst d,?_⟩
  rw [d.add,d.add]
  exact h.next.add k.next

lemma Jet.mul (h : Jet V D t n x α β γ) (k : Jet V D t m y κ φ ψ) (d : Law D) :
    Jet V D t (n+m) (x*y) (α*κ) (β*κ+α*φ) (γ*κ+β*φ+(β*φ+α*ψ)) := by
  refine ⟨h.toFirst.mul k.toFirst d,?_⟩
  rw [prodD d,d.add,prodD d,prodD d]
  have u:=h.next.mul k.value
  have v:=h.rate.mul k.rate
  rw [show n+1+1+m=n+m+1+1 by omega] at u
  rw [show n+1+(m+1)=n+m+1+1 by omega] at v
  exact (u.add v).add (v.add (h.value.mul k.next))

end
end Three.SpaceJet
