import RightProjectConflict

/-! Coefficient jets use the derivative with respect to the leg ratio. -/
namespace Three.RightProject
noncomputable section
open Three RatioLocal SpaceRows SpacePlace SpaceJet RightFit
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {V : ValuationSubring E} {C : SpaceRows.Row E}
  {α β γ θ κ φ ρ ω χ ψ σ τ δ ξ ζ η ι μ : Base V} {n m : ℕ}


lemma coeff (o : Origin G V) (v : Read V t τ)
    (e : RightNear.Step G H p) (i : at0 G x a)
    (u : Read V a α) : SpaceJet.Jet V H t 0 x α 0 0 := by
  refine ⟨⟨Term.plain (o.rational i u),?_⟩,?_⟩
  · simpa only [mul_zero] using (Term.plain (o.rational (e.diff i) (Read.nil V))).bump v
  simpa only [mul_zero] using
    ((Term.plain (o.rational (e.diff (e.diff i)) (Read.nil V))).bump v).bump v

structure Columns (V : ValuationSubring E) (H : E → E) (t : E) (C : SpaceRows.Row E) : Prop where
  α : SpaceJet.Jet V H t 0 C.α (-2) 0 0
  β : SpaceJet.Jet V H t 0 C.β (-1) 0 0
  γ : SpaceJet.Jet V H t 0 C.γ 1 0 0
  θ : SpaceJet.Jet V H t 0 C.θ (-2) 0 0
  K : SpaceJet.Jet V H t 0 C.K (-1) 0 0
  L : SpaceJet.Jet V H t 0 C.L (-1) 0 0
  p₂ : SpaceJet.Jet V H t 0 C.p₂ 6 0 0
  p₁ : SpaceJet.Jet V H t 0 C.p₁ 3 0 0
  p₀ : SpaceJet.Jet V H t 0 C.p₀ 12 0 0
  q₁ : SpaceJet.Jet V H t 0 C.q₁ (-3) 0 0
  q₀ : SpaceJet.Jet V H t 0 C.q₀ 6 0 0
  t₁ : SpaceJet.Jet V H t 0 C.t₁ 1 0 0
  t₀ : SpaceJet.Jet V H t 0 C.t₀ (-6) 0 0

theorem table (o : Origin G V) (v : Read V t τ) (e : RightNear.Step G H p)
    (j : Fit G p C (RightMinus.negative E)) : Columns V H t C := by
  constructor
  · exact coeff o v e j.α.value (by simpa only [RightMinus.negative,Nat.cast_ofNat] using (Read.nat V 2).neg)
  · exact coeff o v e j.β.value ((Read.one V).neg)
  · exact coeff o v e j.γ.value ((Read.one V))
  · exact coeff o v e j.θ.value (by simpa only [RightMinus.negative,Nat.cast_ofNat] using (Read.nat V 2).neg)
  · exact coeff o v e j.K.value ((Read.one V).neg)
  · exact coeff o v e j.L.value ((Read.one V).neg)
  · exact coeff o v e j.p₂.value (by simpa only [RightMinus.negative,Nat.cast_ofNat] using (Read.nat V 6))
  · exact coeff o v e j.p₁.value (by simpa only [RightMinus.negative,Nat.cast_ofNat] using (Read.nat V 3))
  · exact coeff o v e j.p₀.value (by simpa only [RightMinus.negative,Nat.cast_ofNat] using (Read.nat V 12))
  · exact coeff o v e j.q₁.value (by simpa only [RightMinus.negative,Nat.cast_ofNat] using (Read.nat V 3).neg)
  · exact coeff o v e j.q₀.value (by simpa only [RightMinus.negative,Nat.cast_ofNat] using (Read.nat V 6))
  · exact coeff o v e j.t₁.value ((Read.one V))
  · exact coeff o v e j.t₀.value (by simpa only [RightMinus.negative,Nat.cast_ofNat] using (Read.nat V 6).neg)
end
end Three.RightProject
