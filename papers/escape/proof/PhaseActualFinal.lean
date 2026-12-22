import PhaseActualPair

/-! A preserved real prime family of changing isosceles triangles has one free velocity at every spin. -/
namespace Three.PhaseActual
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Axial IsoSample 
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


variable (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S,area r≠0)
include s p u n

theorem changing (j : m.isosceles S) (q : ¬IsoSample.Equal S) :
    ¬algebraicRates S := by
  by_cases b : ℓ=0
  · subst ℓ
    exact IsoSample.changing s p u n j q
  obtain ⟨t,a⟩:=Axial.choose.mp j
  obtain ⟨U,k,f⟩:=Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h ℓ S (germAt U):=⟨s,k⟩
  obtain ⟨F,l₀,l₁⟩:=w.flow u
  have o : Flow m (germAt U) F:=⟨l₀,l₁⟩
  have l:=Jacobi.germ_roots U
  have d:=realize l w a n o b q (fun i=>f _ (Jacobi.pos_root w.valid i))
  obtain ⟨L,c,g,x,y,h⟩:=PhaseGravity.variation l d
  intro r
  have v:=pinned w r c (fun a=>g _ (o.real a)) x y
  exact h.elim (fun t=>t v.1) (fun t=>t v.2)

theorem free (j : m.isosceles S) (q : ¬IsoSample.Equal S) :
    (cartEquations S).height=(positionEquations S).height+5 ∧ oneFreeRate S := by
  have d:=(VelocityGap.detect s p u n).mpr ⟨j,changing s p u n j q⟩
  exact ⟨d,middle_case s p d⟩

end
end Three.PhaseActual
