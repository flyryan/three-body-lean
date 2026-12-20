module

public import LineCensus.Gaps

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Horizon Compass Set Filter Topology
open scoped Matrix Classical

open Beam
variable {m X : Four.Label→ℝ} {G a b c d e f : ℝ}

def row (a b c : ℝ) : Four.Label→ℝ:= ![0,a,a+b,a+b+c]

lemma increasing (s : 0<a) (t : 0<b) (r : 0<c) : StrictMono (row a b c) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact s
  · exact lt_add_of_pos_right _ t
  exact lt_add_of_pos_right _ r

lemma mirror_of_outer (a b : ℝ) : Mirror (row a b a) := by
  have c (i : Four.Label) : row a b a (EqualStep.flip i)+row a b a i = a+b+a := by
    fin_cases i <;> simp [EqualStep.flip,Fin.revPerm,Fin.rev,row];ring
  intro i j
  linarith [c i,c j]

lemma vertical (X : Four.Label→ℝ) : angle (Chords.speed X) ![0,0,1]=X := by
  funext i
  simp [Beam.angle,dotProduct,Fin.sum_univ_three,Chords.speed]

lemma unitZ : (![0,0,1] : V ℝ) ⬝ᵥ ![0,0,1]=1 := by
  simp [dotProduct,Fin.sum_univ_three]

lemma vertical_line (X : Four.Label→ℝ) : Line ![0,0,1] (Chords.speed X) := by
  intro i j
  rw [vertical]
  funext k
  fin_cases k <;> simp [Chords.speed]

theorem allows (g : 0<G) (p : ∀ i,0<m i) (w : PairedOrder m) (x : 0<a) (y : 0<b) :
    Allows G m a b a := by
  let X:=row a b a
  have h : StrictMono X:=increasing x y x
  have f : Apart (Chords.speed X) := fun i j n e=>h.injective.ne n (congrFun e 2)
  have q : StrictMono (angle (Chords.speed X) ![0,0,1]) := by rw [vertical];exact h
  have r:= (paired_order g p f (vertical_line X) unitZ q w).mpr
    (by rw [vertical];exact mirror_of_outer _ _)
  obtain ⟨T,Q,V,h⟩:=r
  refine ⟨Ioi T,Q,V,Chords.speed X,![0,0,1],⟨h.physical,eventually_gt_atTop T,f,h.linear⟩,
    (eventually_gt_atTop T).mono h.planar,h.changes,vertical_line _,unitZ,q,?_⟩
  rw [vertical]
  simp [X,row]

theorem all_gaps (p : ∀ i,0<m i) (w : PairedOrder m) :
    OptionAt m a b c ↔ (0<a ∧ 0<b ∧ a=c) := by
  constructor
  · intro h
    exact ⟨h.positive.1,h.positive.2.1,
      ((h.split p).resolve_right (fun f=>f.1 w)).2⟩
  rintro ⟨u,v,rfl⟩
  exact ⟨1,zero_lt_one,allows zero_lt_one p w u v⟩

end LineCensus
