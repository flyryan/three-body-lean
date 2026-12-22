import SpaceJetSecond

/-! All coefficient derivatives used in the test vanish on specialization. -/
namespace Three.SpaceJet
noncomputable section
open Three RatioLocal SpaceRows SpacePlace 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {C : SpaceRows.Row E}
  {α β γ θ κ φ ρ ω χ ψ σ τ δ ξ ζ η ι μ : Base V} {n m : ℕ}


lemma coefficient (o : Origin G V) (v : Read V t τ) (i : at0 G x a)
    (u : Read V a α) : Jet V D t 0 x α 0 0 := by
  refine ⟨⟨Term.plain (o.rational i u),?_⟩,?_⟩
  · simpa only [mul_zero] using (Term.plain (o.rational i.diff (Read.nil V))).bump v
  simpa only [mul_zero] using ((Term.plain (o.rational i.diff.diff (Read.nil V))).bump v).bump v

structure Table (V : ValuationSubring E) (D : E → E) (t : E) (C : Row E) : Prop where
  α : Jet V D t 0 C.α 0 0 0
  β : Jet V D t 0 C.β 3 0 0
  γ : Jet V D t 0 C.γ (-1) 0 0
  θ : Jet V D t 0 C.θ 0 0 0
  K : Jet V D t 0 C.K (-1) 0 0
  L : Jet V D t 0 C.L (-1) 0 0
  p₂ : Jet V D t 0 C.p₂ 12 0 0
  p₁ : Jet V D t 0 C.p₁ 0 0 0
  p₀ : Jet V D t 0 C.p₀ (-12) 0 0
  q₁ : Jet V D t 0 C.q₁ (-6) 0 0
  q₀ : Jet V D t 0 C.q₀ (-54) 0 0
  t₁ : Jet V D t 0 C.t₁ (-2) 0 0
  t₀ : Jet V D t 0 C.t₀ 12 0 0

theorem table (o : Origin G V) (v : Read V t τ) (j : SpaceRows.Chart G C) :
    Table V D t C := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact coefficient o v j.α (Read.nil V)
  · exact coefficient o v j.β (by simpa using Read.nat V 3)
  · exact coefficient o v j.γ (Read.one V).neg
  · exact coefficient o v j.θ (Read.nil V)
  · exact coefficient o v j.K (Read.one V).neg
  · exact coefficient o v j.L (Read.one V).neg
  · exact coefficient o v j.p₂ (by simpa using Read.nat V 12)
  · exact coefficient o v j.p₁ (Read.nil V)
  · exact coefficient o v j.p₀ (by simpa using (Read.nat V 12).neg)
  · exact coefficient o v j.q₁ (by simpa using (Read.nat V 6).neg)
  · exact coefficient o v j.q₀ (by simpa using (Read.nat V 54).neg)
  · exact coefficient o v j.t₁ (by simpa using (Read.nat V 2).neg)
  · exact coefficient o v j.t₀ (by simpa using Read.nat V 12)

end
end Three.SpaceJet
