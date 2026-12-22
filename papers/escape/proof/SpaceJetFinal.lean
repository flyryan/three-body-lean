import SpaceJetChart

/-! The first two derivatives of the scalar obstruction at projective residue. -/
namespace Three.SpaceJet
noncomputable section
open Three RatioLocal SpaceRows SpacePlace 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {C : SpaceRows.Row E}
  {α β γ θ κ φ ρ ω χ ψ σ τ δ ξ ζ η ι μ : Base V} {n m : ℕ}


lemma readings (d : Law D) (q : Table V D t C) (v : Read V t τ)
    (j : Jet V D t 0 r 0 α δ) (k : Jet V D t 1 w ω β ξ)
    (l : Jet V D t 1 x χ γ ζ) (h : condition C r w x=0) :
    -12*τ-54*ω+12*χ=0 ∧
    -6*α*ω-54*β-2*α*χ+12*γ=0 ∧
    24*τ*α^2-6*δ*ω-12*α*β-54*ξ-2*δ*χ-4*α*γ+12*ζ=0 := by
  have i:=(((q.p₂.mul (j.mul j d) d).add (q.p₁.mul j d) d).add q.p₀ d).bump v
  have a:=((q.q₁.mul j d).add q.q₀ d).mul k d
  have b:=((q.t₁.mul j d).add q.t₀ d).mul l d
  rw [condition,pow_two] at h
  obtain ⟨x₁,x₂,x₃⟩:=((i.add a d).add b d).drop d h
  refine ⟨?_,?_,?_⟩
  · linear_combination x₁
  · linear_combination x₂
  · linear_combination x₃

theorem conflict [CharZero (Base V)]
    (d : Law D) (q : Table V D t C) (v : Scale V t τ w ω)
    (j : Jet V D t 0 r 0 α δ) (k : Jet V D t 1 w ω β ξ)
    (l : Jet V D t 1 x χ γ ζ) (h : condition C r w x=0)
    (a : α=3*ω-χ)
    (b : β= -2*ω^2-18*τ*ω-4*τ^2+3*τ*χ)
    (c : γ=(-2*ω-3*τ)*χ)
    (a₁ : δ= -α*ω+3*β-γ)
    (b₁ : ξ= -4*ω*β-18*τ*β+3*τ*γ-τ*α*χ)
    (c₁ : ζ=(τ*α-2*β)*χ+(-2*ω-3*τ)*γ) : False := by
  obtain ⟨x₀,x₁,x₂⟩:=readings d q v.read j k l h
  obtain ⟨t₀,w₀⟩:=SpaceRows.exclude x₀ a b c a₁ b₁ c₁ x₁ x₂
  exact (v.nz.resolve_left (not_not.mpr t₀)) w₀

end
end Three.SpaceJet
