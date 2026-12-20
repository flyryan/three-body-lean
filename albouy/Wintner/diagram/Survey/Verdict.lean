module

public import Survey.Scope

@[expose] public section
namespace Survey
open Compass Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {α : Type} {m : Label → ℝ} {u : Row Label ℝ} {G : ℝ}
  {i j k l : Label} {A : Input} {D : Table ℝ}

inductive Verdict where
  | badMass
  | noFlatDiagram
  | repeatedLine
  | yes
  | centralGap
  | no
  deriving Repr, DecidableEq

open Verdict

def outcome (x : Input) : Verdict :=
  if !positive x then badMass else
  if !x.flat then noFlatDiagram else
  if !(separatePoints x || triple x) then repeatedLine else
  if x.test then yes else
  if covered x then no else centralGap

def HasDiagram (A : Input) : Prop := ∃ u, Flat u ∧ edge u=A.squares

lemma has_iff : A.flat=true ↔ HasDiagram A := A.flat_ok.trans fits_iff

/-- A positive answer is uniform over orientations, reflections and boosts.
The central exception here has *no* nontrivial diagram symmetry. -/
def Specification (G : ℝ) (x : Input) : Verdict → Prop
  | badMass => ¬∀ i,0<x.masses i
  | noFlatDiagram => ¬HasDiagram x ∧ ¬Possible G x
  | repeatedLine => HasDiagram x ∧ ∀ u,edge u=x.squares → ¬Four.Apart u ∧ ¬Triangle u
  | yes => Possible G x ∧ ∀ u,edge u=x.squares → Realizable G x.masses u
  | centralGap => HasDiagram x ∧ ∀ u,edge u=x.squares →
      Flat u ∧ Four.Apart u ∧ ¬Beam.Independent (fun i=>G*x.masses i) u ∧ ¬Permutes x.masses u
  | no => HasDiagram x ∧ ¬Possible G x

lemma make_all (g : 0<G) (p : positive A=true) (j : separatePoints A=true ∨ triple A=true)
    (h : A.test=true) (e : edge u=A.squares) : Realizable G A.masses u := by
  have v:=A.test_ok.mp h
  rw [←e,←diagram_iff] at v
  have r:=j.imp (apart_iff e).mp (triple_iff e).mp
  exact sufficient g (positive_iff.mp p) r v.1 v.moves

lemma exception (g : 0<G) (h : A.flat=true) (j : separatePoints A=true ∨ triple A=true)
    (t : ¬A.test=true) (c : ¬covered A=true) : Specification G A centralGap := by
  refine ⟨has_iff.mp h,?_⟩
  intro u w
  have z:=mt (covered_iff g w).mpr c
  have d:=(j.imp (apart_iff w).mp (triple_iff w).mp).resolve_right (fun e=>z (.inr e))
  have f:=A.flat_ok.mp h
  rw [←w] at f
  have a:=flat_gram.mpr f.2.2.2.2
  refine ⟨a,d,fun n=>z (.inl ⟨d,n⟩),fun o=>t (A.test_ok.mpr ?_)⟩
  rw [←w,←diagram_iff,unordered d]
  exact ⟨a,o⟩

theorem outcome_ok (g : 0<G) (x : Input) : Specification G x (outcome x) := by
  unfold outcome
  split
  · rename_i b
    exact mt positive_iff.mpr (by simpa using b)
  rename_i y
  have p : positive x=true := by simpa using y
  split
  · rename_i b
    have z : ¬x.flat=true := by simpa using b
    exact ⟨mt has_iff.mpr z,fun r=>z r.flat⟩
  rename_i y'
  have h : x.flat=true := by simpa using y'
  split
  · rename_i b
    have j : ¬(separatePoints x=true ∨ triple x=true) := by simpa using b
    push Not at j
    exact ⟨has_iff.mp h,fun _ w=>⟨mt (apart_iff w).mpr j.1,mt (triple_iff w).mpr j.2⟩⟩
  rename_i b
  have j : separatePoints x=true ∨ triple x=true := by
    by_cases s : separatePoints x=true
    · exact .inl s
    exact .inr (by simpa [s] using b)
  split
  · rename_i k
    have M {u : Row Label ℝ} (d : edge u=x.squares) := make_all g p j k d
    obtain ⟨u,_,w⟩:=has_iff.mp h
    exact ⟨⟨u,w,M w⟩,fun _ y=>M y⟩
  rename_i t
  split
  · rename_i a
    exact ⟨has_iff.mp h,mt (measured g p a).mpr t⟩
  rename_i c
  exact exception g h j t c

end Survey
