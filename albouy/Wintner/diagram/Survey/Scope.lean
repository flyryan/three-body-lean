module

public import Survey.Triangle

@[expose] public section
namespace Survey
open Compass Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {α : Type} {m : Label → ℝ} {u : Row Label ℝ} {G : ℝ}
  {i j k l : Label} {A : Input} {D : Table ℝ}

def positive (x : Input) : Bool := decide (∀ i,0<x.mass i)
def separatePoints (x : Input) : Bool := decide (∀ i j,i≠j → x.data i j≠0)
def covered (x : Input) : Bool := if separatePoints x then !central x else triple x

lemma positive_iff : positive A=true ↔ ∀ i,0<A.masses i := by
  simp only [positive,decide_eq_true_eq,Input.masses]
  norm_cast

lemma apart_iff (w : edge u=A.squares) : separatePoints A=true ↔ Four.Apart u := by
  simp only [separatePoints,decide_eq_true_eq,ne_eq,zero_iff w,Four.Apart]

lemma triangle_not_apart (p : Triangle u) : ¬Four.Apart u := by
  obtain ⟨e,h,_⟩:=p
  exact fun z=>z _ _ (e.injective.ne (by decide)) h

theorem covered_iff (g : 0<G) (w : edge u=A.squares) :
    covered A=true ↔ Covered G A.masses u := by
  unfold covered
  split
  · rename_i h
    have a:=(apart_iff w).mp h
    rw [Bool.not_eq_true',distinct_iff g w a]
    exact ⟨fun y=>.inl ⟨a,y⟩,fun z=> (z.resolve_right (fun b=>triangle_not_apart b a)).2⟩
  rename_i h
  rw [triple_iff w]
  exact ⟨Or.inr,fun z=>z.resolve_left (fun b=>h ((apart_iff w).mpr b.1))⟩

lemma realized_flat (a : Realizable G m u) : Flat u := by
  obtain ⟨T,q,v,h⟩:=a
  have k : Continuous (fun a : Row Label ℝ => (base a).det) := by
    simp only [Matrix.det_fin_three,base,Matrix.of_apply,Pi.sub_apply]
    fun_prop
  have j := (k.tendsto u).comp h.linear
  apply Horizon.flat_iff.mpr
  refine tendsto_nhds_unique j (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop T] with s p
  have w : Flat (q s):=h.planar s p
  exact (Horizon.flat_iff.mp (w.scaled s⁻¹)).symm

/-- Physical existence for the six measurements, allowing a choice of velocities. -/
def Possible (G : ℝ) (x : Input) : Prop :=
  ∃ u,edge u=x.squares ∧ Realizable G x.masses u

lemma Possible.flat (r : Possible G A) : A.flat=true := by
  obtain ⟨v,w,p⟩:=r
  exact A.flat_ok.mpr (fits_iff.mpr ⟨v,realized_flat p,w⟩)

theorem measured (g : 0<G) (p : positive A=true) (h : covered A=true) :
    A.test=true ↔ Possible G A :=
  Input.raw_iff g (positive_iff.mp p) (fun _ e=>(covered_iff g e).mp h)

end Survey
