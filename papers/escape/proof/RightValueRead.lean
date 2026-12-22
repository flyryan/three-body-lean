import RightBoundFinal

/-! Equilibria follow after regularity, before considering the rate of vanishing. -/
namespace Three.RightValue
noncomputable section
open Three RatioLocal SpaceRows SpaceMap LineValue LineTame LinePole RightMass RightGerm SpaceBound
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {A B α β γ δ χ ρ φ ω κ τ : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}

lemma read (a : Quiet P H) (q : RightGerm.Table P z C A B) (h : SpaceRows.System C H r w x)
    (i : Value P r ρ) (j : Value P w ω) (k : Value P x χ) :
    -(ρ+1)*(ω+2)+χ=0 ∧ 4*ρ^2-(ρ+5)*χ+8*ρ-2*ω^2-2*ω+4=0 ∧ (ρ-2*ω-3)*χ=0 ∧
    SpaceRows.condition (RightPlus.positive A B) ρ ω χ=0 := by
  have b:Value P (radial C r w x) (-2*ρ-ω+χ-2):=by
    unfold radial
    convert ((((q.α.value.mul i).add (q.β.value.mul j)).add (q.γ.value.mul k)).add q.θ.value) using 1
    ring
  have f:=a.small _ i.reg
  have g:=a.small _ j.reg
  have l:=a.small _ k.reg
  rw [h.first] at f
  rw [h.second] at g
  rw [h.third] at l
  have m:=(((q.p₂.value.mul (i.pow 2)).add (q.p₁.value.mul i)).add q.p₀.value).add
    (((q.q₁.value.mul i).add q.q₀.value).mul j)
  have o:=m.add (((q.t₁.value.mul i).add q.t₀.value).mul k)
  have v:=h.test
  unfold condition at v
  rw [v] at o
  have u:Value P 4 4:=by simpa using P.nat 4
  have n:Value P 6 6:=by simpa using P.nat 6
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -f.unique ((i.neg.mul j).add b)
  · linear_combination -g.unique ((((((u.mul (i.pow 2)).sub
      ((SpaceBound.two P).mul (j.pow 2))).sub (n.mul j)).sub u).sub
      (u.mul b)).add (((q.K.value.mul i).add q.L.value).mul k))
  · exact Eq.symm <| l.unique (((i.sub ((SpaceBound.two P).mul j)).sub (SpaceBound.three P)).mul k)
  · exact o.unique P.zero

end
end Three.RightValue
