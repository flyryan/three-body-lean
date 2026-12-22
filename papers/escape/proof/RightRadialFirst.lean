import RightProjectFinal

/-! Homogeneous first derivatives at radial rate one. -/
namespace Three.RightRadial
noncomputable section
open Three RatioLocal SpaceRows SpacePlace SpaceJet RightFit RightProject
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {V : ValuationSubring E} {C : SpaceRows.Row E}
  {α β γ θ κ φ ρ ω χ ψ σ τ δ ξ ζ η ι μ : Base V} {n m : ℕ}

lemma rates (q : Columns V D t C) (v : Read V t τ)
    (m : SpaceRows.System C D r w x)
    (i : Term V t 0 r 1) (j : Term V t 1 w ω) (k : Term V t 1 x χ) :
    First V D t 0 r 1 (-2*ω-4*τ+χ) ∧
    First V D t 1 w ω (16*τ^2-2*ω^2-2*τ*ω-6*τ*χ) ∧
    First V D t 1 x χ (-2*(ω+τ)*χ) := by
  have h : Term V t 1 (radial C r w x) (-ω-4*τ+χ) := by
    have o:=((((q.α.value.mul i).bump v).add (q.β.value.mul j)).add
      (q.γ.value.mul k)).add (q.θ.value.bump v)
    exact o.congr rfl (by ring)
  have u : Term V t 0 2 2:=by simpa using SpaceSlope.numeral V 2 t
  have b : Term V t 0 3 3:=by simpa using SpaceSlope.numeral V 3 t
  have f : Term V t 0 4 4:=by simpa using SpaceSlope.numeral V 4 t
  have y : Term V t 0 6 6:=by simpa using SpaceSlope.numeral V 6 t
  refine ⟨⟨i,?_⟩,⟨j,?_⟩,⟨k,?_⟩⟩
  · exact (h.sub (i.mul j)).congr (by rw [m.first];ring) (by ring)
  · have a:=(((f.mul (i.mul i)).bump v).bump v).sub (u.mul (j.mul j))
    have l:=(a.sub ((y.mul j).bump v)).sub ((f.bump v).bump v)
    have p:=(l.sub ((f.mul h).bump v)).add ((((q.K.value.mul i).add q.L.value).mul k).bump v)
    exact p.congr (by rw [m.second];ring) (by ring)
  · exact ((((i.bump v).sub (u.mul j)).sub (b.bump v)).mul k).congr
      m.third.symm (by ring)

end
end Three.RightRadial
