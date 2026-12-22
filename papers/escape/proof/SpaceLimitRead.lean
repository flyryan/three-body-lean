import SpaceBoundFinal

/-! The vanishing of derivatives gives three equilibrium equations and one constraint. -/
namespace Three.SpaceLimit
noncomputable section
open Three RatioLocal SpaceRows SpaceMap SpaceLift LineValue LineTame LinePole
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {α β γ δ χ ρ φ ω : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


lemma read (a : Quiet P H) (q : Table P C) (h : SpaceRows.System C H r w x)
    (i : Value P r ρ) (j : Value P w ω) (k : Value P x χ) :
    0=(3-ρ)*ω-χ ∧ 0=4*ρ^2-2*ω^2-18*ω-4+(3-ρ)*χ ∧ 0=(ρ-2*ω-3)*χ ∧
    12*ρ^2-12+(-6*ρ-54)*ω+(-2*ρ+12)*χ=0 := by
  have b:Value P (radial C r w x) (3*ω-χ):=by
    unfold radial
    convert ((((q.α.mul i).add (q.β.mul j)).add (q.γ.mul k)).add q.θ) using 1
    ring
  have f:=a.small _ i.reg
  have g:=a.small _ j.reg
  have l:=a.small _ k.reg
  rw [h.first] at f
  rw [h.second] at g
  rw [h.third] at l
  have m:=(((q.p₂.mul (i.pow 2)).add (q.p₁.mul i)).add q.p₀).add
    (((q.q₁.mul i).add q.q₀).mul j)
  have o:=m.add (((q.t₁.mul i).add q.t₀).mul k)
  have v:=h.test
  unfold condition at v
  rw [v] at o
  have u:Value P 4 4:=by simpa using P.nat 4
  have n:Value P 6 6:=by simpa using P.nat 6
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination f.unique ((i.neg.mul j).add b)
  · linear_combination g.unique ((((((u.mul (i.pow 2)).sub
      ((SpaceBound.two P).mul (j.pow 2))).sub (n.mul j)).sub u).sub
      (u.mul b)).add (((q.K.mul i).add q.L).mul k))
  · exact l.unique (((i.sub ((SpaceBound.two P).mul j)).sub (SpaceBound.three P)).mul k)
  · linear_combination o.unique P.zero

end
end Three.SpaceLimit
