import RightProjectScale

/-! Read the scalar constraint and its first two derivatives with pole weights. -/
namespace Three.RightProject
noncomputable section
open Three RatioLocal SpaceRows SpacePlace SpaceJet RightFit
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {V : ValuationSubring E} {C : SpaceRows.Row E}
  {α β γ θ κ φ ρ ω χ ψ σ τ δ ξ ζ η ι μ : Base V} {n m : ℕ}


lemma readings (d : Law D) (q : Columns V D t C) (v : Read V t τ)
    (j : SpaceJet.Jet V D t 0 r 1 α δ) (k : SpaceJet.Jet V D t 1 w ω β ξ)
    (l : SpaceJet.Jet V D t 1 x χ γ ζ) (h : condition C r w x=0) :
    21*τ+3*ω-5*χ=0 ∧
    15*τ*α+3*β-3*α*ω+α*χ-5*γ=0 ∧
    15*τ*δ+12*τ*α^2+3*ξ-3*δ*ω-6*α*β+δ*χ+2*α*γ-5*ζ=0 := by
  have i:=(((q.p₂.mul (j.mul j d) d).add (q.p₁.mul j d) d).add q.p₀ d).bump v
  have a:=((q.q₁.mul j d).add q.q₀ d).mul k d
  have b:=((q.t₁.mul j d).add q.t₀ d).mul l d
  rw [condition,pow_two] at h
  obtain ⟨x₁,x₂,x₃⟩:=((i.add a d).add b d).drop d h
  refine ⟨?_,?_,?_⟩
  · linear_combination x₁
  · linear_combination x₂
  · linear_combination x₃

end
end Three.RightProject
