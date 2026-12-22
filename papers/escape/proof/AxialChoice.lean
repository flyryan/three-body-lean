import JacobiSix

/-! Choose the base of the isosceles triangle. The two other edges will be
compared in a fixed order regardless of the mass labels. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {t : Edge} {S : Set Snapshot} {r : Snapshot}

def left : Edge → Edge
  | .x => .y
  | .y => .x
  | .z => .x
def right : Edge → Edge
  | .x => .z
  | .y => .z
  | .z => .y

def twin (m : Data) (t : Edge) := Jacobi.opposite m (left t)
def apex (m : Data) (t : Edge) := Jacobi.opposite m t

lemma positive (m : Data) (e) : 0<Jacobi.opposite m e := by
  cases e
  · exact m.h₃
  · exact m.h₁
  exact m.h₂

structure Match (m : Data) (t : Edge) (S : Set Snapshot) : Prop where
  mass : twin m t=Jacobi.opposite m (right t)
  dist : ∀ r∈S, RealPhase.dist r.1.pair (left t)=RealPhase.dist r.1.pair (right t)
  rate : ∀ r∈S, Radial.radial r (left t)=Radial.radial r (right t)

lemma other {e j : Edge} (n : e≠j) :
    ∃ t, (left t=e ∧ right t=j) ∨ (left t=j ∧ right t=e) := by
  cases e <;> cases j <;> try exact (n rfl).elim
  · exact ⟨.z,by decide⟩
  · exact ⟨.y,by decide⟩
  · exact ⟨.z,by decide⟩
  · exact ⟨.x,by decide⟩
  · exact ⟨.y,by decide⟩
  exact ⟨.x,by decide⟩

lemma choose : m.isosceles S ↔ ∃ t, Match m t S := by
  constructor
  · rintro ⟨e,j,n,v,b⟩
    obtain ⟨t,g⟩ := other n
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨t,v,fun r i => (b r i).1,fun r i => (b r i).2⟩
    exact ⟨t,v.symm,fun r i => (b r i).1.symm,fun r i => (b r i).2.symm⟩
  rintro ⟨t,a⟩
  exact ⟨left t,right t,by cases t <;> decide,a.mass,fun r i => ⟨a.dist r i,a.rate r i⟩⟩

end
end Three.Axial
