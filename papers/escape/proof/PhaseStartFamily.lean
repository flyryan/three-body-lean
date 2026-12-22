import PhaseCountFinal

/-! Every preserved real prime family with exactly five equations over positions. -/
namespace Three.PhaseStart
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


open scoped Classical

theorem linear (e : S ⊆ m.shell h ℓ) (a : (cartEquations S).IsPrime) (u : m.Persists S)
    (l : Straight S) : IsoStart.five S ↔ ¬Euler m S := by
  by_cases z : ℓ=0
  · subst ℓ
    exact IsoStart.linear e a u l
  have b : Euler m S:=Ruler.same e a u z l
  refine ⟨?_,fun h=>(h b).elim⟩
  intro k
  obtain ⟨⟨i,x⟩,_⟩:=middle_case e a k
  exact fun c=>x (((LinePhysical.euler_iff e a u l).mp c) i)

theorem family (e : S ⊆ m.shell h ℓ) (a : (cartEquations S).IsPrime) (u : m.Persists S) :
    IsoStart.five S ↔ if Straight S then ¬Euler m S else
      PhaseCount.Repeated S ∧ ¬IsoSample.Equal S := by
  split
  · exact linear e a u ‹_›
  rename_i k
  have n : ∃ r∈S,area r≠0:=by by_contra! z;exact k z
  exact PhaseCount.repeated_iff e a u n

end
end Three.PhaseStart
