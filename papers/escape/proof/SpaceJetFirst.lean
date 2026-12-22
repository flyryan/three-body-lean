import SpaceJetData

/-! Weighted first derivatives, with no derivative taken on the scaling element. -/
namespace Three.SpaceJet
noncomputable section
open Three RatioLocal SpaceRows SpacePlace 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {C : SpaceRows.Row E}
  {α β γ θ κ φ ρ ω χ ψ σ τ δ ξ ζ η ι μ : Base V} {n m : ℕ}


structure First (V : ValuationSubring E) (D : E → E) (t : E) (n : ℕ)
    (x : E) (α β : Base V) : Prop where
  value : Term V t n x α
  rate : Term V t (n+1) (D x) β

lemma First.bump (h : First V D t n x α β) (k : Read V t τ) :
    First V D t (n+1) x (τ*α) (τ*β) := ⟨h.value.bump k,h.rate.bump k⟩

lemma First.congr (h : First V D t n x α β) (l : x=y) (u : α=γ) (v : β=δ) :
    First V D t n y γ δ := l ▸ u ▸ v ▸ h

lemma First.drop (h : First V D t n x α β) (d : Law D) (l : x=0) : α=0 ∧ β=0 :=
  ⟨h.value.vanish l,h.rate.vanish (by rw [l,d.zero])⟩

lemma First.add (h : First V D t n x α β) (k : First V D t n y γ δ) (d : Law D) :
    First V D t n (x+y) (α+γ) (β+δ) :=
  ⟨h.value.add k.value,(h.rate.add k.rate).congr (d.add x y).symm rfl⟩

lemma First.sub (h : First V D t n x α β) (k : First V D t n y γ δ) (d : Law D) :
    First V D t n (x-y) (α-γ) (β-δ) :=
  ⟨h.value.sub k.value,(h.rate.sub k.rate).congr (d.sub x y).symm rfl⟩

lemma First.mul (h : First V D t n x α β) (k : First V D t m y γ δ) (d : Law D) :
    First V D t (n+m) (x*y) (α*γ) (β*γ+α*δ) := by
  refine ⟨h.value.mul k.value,?_⟩
  have u:=h.rate.mul k.value
  rw [show n+1+m=n+m+1 by omega] at u
  exact (u.add (h.value.mul k.rate)).congr (prodD d x y).symm rfl


end
end Three.SpaceJet
