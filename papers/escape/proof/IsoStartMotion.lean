import IsoStartCount

/-! One-state all-degree test for the actual triangular arc. -/
namespace Three.IsoStart
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample IsoDegrees Stretch
variable {m : Data} {h : ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


lemma full_arc (c : m.CartesianMotion I p v) (j : s∈I) :
    Full t (hull m (p s,v s)) → Full t (arc I p v) := by
  intro a f y
  have e : recorded t f∈equationsOf (arc I p v) := by
    rintro _ ⟨r,l,rfl⟩
    rw [←RingHom.comp_apply,measured (Trace.valid c r l)]
    exact y r l
  rw [exact_ideal c j] at e
  apply a
  intro r z
  rw [←measured z.1]
  exact z.2 e

theorem triangular (c : m.CartesianMotion I p v) (j : s∈I)
    (z : m.angular (p s) (v s)=0) (l : ¬AlongLine (p s,v s))
    (a : Match m t {(p s,v s)}) :
    let S:=arc I p v
    Match m t S ∧ (algebraicRates S ↔ IsoEqual.test (p s,v s)) ∧
      (Full t S ↔ ¬IsoEqual.test (p s,v s)) := by
  dsimp only
  have k : (p s,v s)∈m.shell (m.energy (p s) (v s)) 0 := ⟨Trace.valid c _ (holds j),rfl,z⟩
  have d:=IsoJets.from_state k a
  have n : ∃ r∈hull m (p s,v s),area r≠0:=by
    by_contra! y
    exact l ((aligned k).mp y)
  have i:=contains_arc c j
  refine ⟨⟨d.mass,fun r b=>d.dist _ (i b),fun r b=>d.rate _ (i b)⟩,?_,?_⟩
  · rw [←rates_iff (arc_prime c j),(same_equations c j).1,(same_equations c j).2,
      rates_iff (cart_prime k),criterion (level k) (cart_prime k) (persistent _ _) n d,
      IsoEqual.exact_hull k.1]
  constructor
  · intro b e
    exact b.different (fun r u=>(IsoEqual.sufficient k.1 e (i u)).1)
  intro e
  exact full_arc c j ((independent_iff (level k) (cart_prime k) (persistent _ _) n d).mpr
    (mt (IsoEqual.exact_hull k.1).mp e))

end
end Three.IsoStart
