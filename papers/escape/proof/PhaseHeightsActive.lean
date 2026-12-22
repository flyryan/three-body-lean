import PhaseSpaceFinal

/-! A free velocity at nonzero angular momentum forces some triangle of positive area. -/
namespace Three.PhaseHeights
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


theorem active (e : S ⊆ m.shell h ℓ) (a : (cartEquations S).IsPrime) (u : m.Persists S)
    (l : ℓ≠0) (k : IsoStart.five S) : ∃ r∈S,area r≠0 := by
  by_contra! z
  exact (PhaseStart.linear e a u z).mp k (Ruler.same e a u l z)

theorem rotated (c : m.CartesianMotion I p v) (i : s∈I)
    (l : m.angular (p s) (v s)≠0) (b : PhaseStart.test m (p s,v s)) :
    let A:=arc I p v
    (cartEquations A).height=8 ∧ (positionEquations A).height=3 ∧
      ∃ t j, Pattern m t j (m.angular (p s) (v s)) A ∧
        PhaseSpace.Exact t j (m.angular (p s) (v s)) A := by
  dsimp only
  have a:=at_level c i (holds i)
  have e:=level a
  have g:=cart_prime a
  have u:=persistent m (p s,v s)
  have k:=(PhaseStart.classify a).mpr b
  have n:=active e g u l k
  obtain ⟨x,y⟩:=PhaseUpper.counts e g u n l k
  obtain ⟨t,j,d,f⟩:=PhaseSpace.describe e g u n l k
  have r:=same_equations c i
  rw [r.1,r.2]
  refine ⟨x,y,t,j,?_,?_⟩
  · exact ⟨⟨d.1.mass,fun z h=>d.1.dist z (contains_arc c i h),
      fun z h=>d.1.rate z (contains_arc c i h)⟩,fun z h=>d.2 z (contains_arc c i h)⟩
  unfold PhaseSpace.Exact
  rw [r.2]
  exact f

end
end Three.PhaseHeights
