import SpaceSlopeInputs

/-! Apply one more differentiated equation to the three scaled rates. -/
namespace Three.SpaceSlope
noncomputable section
open Three RatioLocal SpaceRows SpacePlace SpaceJet
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {C : SpaceRows.Row E}
  {α β γ θ κ φ ρ ω χ ψ σ τ δ ξ ζ η ι μ : Base V} {n m : ℕ}


lemma fixed (d : Law D) (V : ValuationSubring E) (n : ℕ) (t : E) :
    First V D t 0 (n:E) (n:Base V) 0 := by
  have g (n : ℕ) : D (n:E)=0:=by
    induction n with
    | zero => rw [Nat.cast_zero,d.zero]
    | succ n a => rw [Nat.cast_succ,d.add,a,d.one,add_zero]
  exact ⟨numeral V n t,by rw [g n]; exact Term.zero V 1 t⟩

lemma second (d : Law D) (q : Table V D t C) (v : Read V t τ)
    (m : SpaceRows.System C D r w x)
    (i : First V D t 0 r 0 α) (j : First V D t 1 w ω β) (k : First V D t 1 x χ γ) :
    SpaceJet.Jet V D t 0 r 0 α (-α*ω+3*β-γ) ∧
    SpaceJet.Jet V D t 1 w ω β (-4*ω*β-18*τ*β+3*τ*γ-τ*α*χ) ∧
    SpaceJet.Jet V D t 1 x χ γ ((τ*α-2*β)*χ+(-2*ω-3*τ)*γ) := by
  have h : First V D t 1 (radial C r w x) (3*ω-χ) (3*β-γ) := by
    have o:=((((q.α.toFirst.mul i d).bump v).add (q.β.toFirst.mul j d) d).add
      (q.γ.toFirst.mul k d) d).add (q.θ.toFirst.bump v) d
    exact o.congr rfl (by ring) (by ring)
  have u : First V D t 0 2 2 0:=by simpa using fixed d V 2 t
  have b : First V D t 0 3 3 0:=by simpa using fixed d V 3 t
  have f : First V D t 0 4 4 0:=by simpa using fixed d V 4 t
  have y : First V D t 0 6 6 0:=by simpa using fixed d V 6 t
  refine ⟨⟨i,?_⟩,⟨j,?_⟩,⟨k,?_⟩⟩
  · exact (h.sub (i.mul j d) d).rate.congr (congrArg D (by rw [m.first];ring)) (by ring)
  · have a:=(((f.mul (i.mul i d) d).bump v).bump v).sub (u.mul (j.mul j d) d) d
    have l:=(a.sub ((y.mul j d).bump v) d).sub ((f.bump v).bump v) d
    have p:=(l.sub ((f.mul h d).bump v) d).add
      ((((q.K.toFirst.mul i d).add q.L.toFirst d).mul k d).bump v) d
    exact p.rate.congr (congrArg D (by rw [m.second];ring)) (by ring)
  · exact ((((i.bump v).sub (u.mul j d) d).sub (b.bump v) d).mul k d).rate.congr
      (congrArg D m.third.symm) (by ring)

end
end Three.SpaceSlope
