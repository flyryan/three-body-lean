import PhaseSectorPattern

/-! At nonzero angular momentum, recover the entire real family from the selected axis. -/
namespace Three.PhaseSector
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool}


def family (m : Data) (t : Edge) (r : Snapshot) :=
  SpinRates.states m (m.energy r.1 r.2) (m.angular r.1 r.2) t (chosen t r)
    (Place.bearing t r.1.pair)

theorem identified (v : m.Valid r) (a : turns m t r) : hull m r = family m t r := by
  have k : r∈m.shell (m.energy r.1 r.2) (m.angular r.1 r.2):=⟨v,rfl,rfl⟩
  have s:=level k
  have u:=persistent m r
  have p:=cart_prime k
  have b:=(PhaseStart.classify k).mpr (good a)
  have n:=PhaseHeights.active s p u a.1 b
  obtain ⟨U,j,y⟩:=Jacobi.generic (W:=relative '' hull m r) ((same_prime s).mp p)
  have w : Ruler.At m (m.energy r.1 r.2) (m.angular r.1 r.2) (hull m r) (germAt U):=⟨s,j⟩
  have z (i) : 0<germAt U (rootVar i):=y _ (Jacobi.pos_root w.valid i)
  obtain ⟨F,Z,e⟩:=Dilation.actual w u n ((VelocityGap.detect s p u n).mp b).2 z
  exact SpinRates.equality w n (family_choice k a) a.1 (Trace.closed k) e (seed v)

theorem ordinary (c : m.CartesianMotion I p v) (i : s∈I) (a : turns m t (p s,v s)) :
    let A:=arc I p v
    let S:=family m t (p s,v s)
    A⊆S ∧ cartEquations A=cartEquations S ∧ positionEquations A=positionEquations S := by
  dsimp only
  rw [←identified (Trace.valid c _ (holds i)) a]
  exact ⟨contains_arc c i,same_equations c i⟩

end
end Three.PhaseSector
