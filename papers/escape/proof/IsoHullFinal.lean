import IsoHullClosure

/-! All equations on any ordinary arc and the actual zero locus on its physical energy. -/
namespace Three.IsoHull
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineLaunch IsoSample IsoDegrees Stretch
variable {m : Data} {h : ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {w : Bool → V ℝ}


def family (m : Data) (h : ℝ) (t : Edge) (r : Snapshot) :=
  {b | Place.Test m h t (ref t r) b}

theorem identified (k : r∈m.shell h 0) (l : ¬AlongLine r)
    (a : Match m t {r}) (z : ¬IsoEqual.test r) :
    hull m r=family m h t r :=
  Set.ext (complete k l a z).test

theorem project (k : r∈m.shell h 0) (l : ¬AlongLine r)
    (a : Match m t {r}) (z : ¬IsoEqual.test r) (q : Triple) :
    (∃ v,(q,v)∈hull m r) ↔ Place.Position m h t (ref t r) q := (complete k l a z).project q

theorem ordinary (k : r∈m.shell h 0) (l : ¬AlongLine r)
    (a : Match m t {r}) (z : ¬IsoEqual.test r) (c : m.CartesianMotion I p v)
    (i : s∈I) (f : (p s,v s)=r) :
    let A:=arc I p v
    let T:=family m h t r
    A⊆T ∧ cartEquations A=cartEquations T ∧ positionEquations A=positionEquations T ∧
    equationsOf A=equationsOf T ∧
    ∀ b,m.Valid b → (b∈T ↔ m.energy b.1 b.2=h ∧ ordinaryZeros A b) := by
  subst r
  dsimp only
  rw [←identified k l a z]
  obtain ⟨x,y⟩:=same_equations c i
  refine ⟨contains_arc c i,x,y,(exact_ideal c i).trans (Trace.equations k.1).symm,?_⟩
  intro b j
  rw [ordinaryZeros,x]
  exact cartesian_exact (fun _ v=>v.1) (fun _ v=>(level k v).2.1)
    ((Trace.equations k.1) ▸ zeros m (p s,v s)) j

end
end Three.IsoHull
