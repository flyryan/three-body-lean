import IsoAxesPair

/-! Coordinate-free velocity variation along two nonrotating axes. -/
namespace Three.IsoAxes
noncomputable section
open ZPlane LogPole LinePole
variable {E : Type} [Field E] [CharZero E] {F W : E → E}
  {X U : V E} {a s x : E}
  {c : ℝ →+* E} {G m M : ℝ} {d b : E} {Y V₀ : V E}


variable (p : Pair c G m M F X Y U V₀ x d a b)
include p

theorem Pair.variation (k : x^3≠d^3) :
    ∃ W : E → E, Law W ∧ (∀ z,F z=0 → W z=0) ∧ W ∘ X=0 ∧ W ∘ Y=0 ∧
      (W ∘ U≠0 ∨ W ∘ V₀≠0) := by
  have z : a≠b := fun h => k (IsoPair.same p.model h)
  obtain ⟨W,l,f,u,v,h⟩:=IsoPair.changing p.model z
  obtain ⟨m,n⟩:=p.fixed l f u v
  refine ⟨W,l,f,m,n,?_⟩
  rcases h with t|t
  · exact Or.inl (fun o=>t (p.base.hold l m o))
  exact Or.inr (fun o=>t (p.altitude.hold l n o))

theorem Pair.rigid [LinearOrder E] [IsStrictOrderedRing E]
    (pinned : ∀ W : E → E, Law W → (∀ t,W (c t)=0) →
      W ∘ X=0 → W ∘ Y=0 → W ∘ U=0 ∧ W ∘ V₀=0) : x=d := by
  by_contra h
  have k : x^3≠d^3 := fun e => h ((Odd.strictMono_pow (by decide : Odd 3)).injective e)
  obtain ⟨W,l,f,u,v,z⟩:=p.variation k
  obtain ⟨j,m⟩:=pinned W l (fun t => f _ (p.fix t)) u v
  exact z.elim (fun t => t j) (fun t => t m)

end
end Three.IsoAxes
