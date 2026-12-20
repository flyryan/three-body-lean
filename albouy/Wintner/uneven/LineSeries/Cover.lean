module

public import LineSeries.Response

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

variable [CommRing R]
variable {d : Seed R} {p q : Tape R} {c : Col}

variable {a b e : R} {K W B Z Y : Pairs R} {X U V T : Vec R}

/-- At zero shear the side column has a common factor. The other columns
are longitudinal to first order. -/
def Small (e : R) (U : Vec R) : Prop := ∃ V : Vec R, U=e • V

def Cover (e : R) (X T : Vec R) (flat : Prop) (c : Col) (V : Vec R) : Prop :=
  if flat ∧ c=.side then Small e V else Tube e X T V

variable {flat : Prop}

lemma Cover.zero (e : R) (X T : Vec R) (flat : Prop) (c : Col) :
    Cover e X T flat c 0 := by
  unfold Cover
  split
  · exact ⟨0,by simp⟩
  · exact Tube.zero ..

lemma Cover.scale (f : Cover e X T flat c U) (r : R) : Cover e X T flat c (r • U) := by
  unfold Cover at *
  by_cases hh : flat ∧ c=.side <;> simp [hh] at f ⊢
  · obtain ⟨Y,rfl⟩:=f
    exact ⟨r • Y,by module⟩
  · exact f.scale r

lemma Cover.add (f : Cover e X T flat c U) (g : Cover e X T flat c V) :
    Cover e X T flat c (U+V) := by
  unfold Cover at *
  by_cases hh : flat ∧ c=.side <;> simp [hh] at f g ⊢
  · obtain ⟨Y,rfl⟩:=f
    obtain ⟨Z,rfl⟩:=g
    exact ⟨Y+Z,by module⟩
  · exact f.add g

lemma Cover.sum {ι : Type} (v : ι→Vec R) (S : Finset ι)
    (h : ∀ i∈S, Cover e X T flat c (v i)) : Cover e X T flat c (∑ i∈S, v i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact zero ..
  | @insert x t ht ih =>
    rw [sum_insert ht]
    exact (h x (mem_insert_self ..)).add
      (ih (fun i gi=>h i (mem_insert_of_mem gi)))

lemma Cover.transfer {μ : Vec R} (f : Cover e X T flat c V) (g : ValidEdges X T W)
    (d : Preserves μ K X T) (h : Layer e W K B) :
    Cover e X T flat c (act μ B V) := by
  unfold Cover at *
  by_cases hh : flat ∧ c=.side <;> simp [hh] at f ⊢
  · obtain ⟨Y,rfl⟩:=f
    exact ⟨_,map_smul _ _ Y⟩
  · exact f.transfer g d h

lemma Cover.product (f : Cover e X T flat c U) (g : Cover e X T flat c V)
    (u : ValidEdges X T W) : Layer e W (diff X * diff X) (diff U * diff V) := by
  unfold Cover at *
  by_cases hh : flat ∧ c=.side <;> simp [hh] at f g
  · obtain ⟨Y,rfl⟩:=f
    obtain ⟨Z,rfl⟩:=g
    refine ⟨0,0,diff Y*diff Z,fun i j _=>?_⟩
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,diff]
    ring
  · exact (f.drop u).mul (g.drop u)

end LineSeries
