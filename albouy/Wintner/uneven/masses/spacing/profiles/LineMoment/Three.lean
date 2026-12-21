module

public import LineMoment.Answer

@[expose] public section
noncomputable section
namespace LineMoment
open Four Tilt Horizon Beam Strait Firth Set Filter Topology
open scoped Matrix Classical
variable {m : Label → ℝ} {q v : ℝ → Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {o : Label} {x y z : V ℝ} {α β γ G μ : ℝ}

namespace Example

def M : Label → ℝ := ![14931783,4417700,1450080,64630908]
def X : Label → ℝ := ![0,2,3,6]
def Y : Label → ℝ := ![0,0,899,608]

lemma sorted : StrictMono X := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [X] at *

lemma free : area 0 1 2 X Y ≠ 0 := by norm_num [area,X,Y]

lemma plot : Plot X Y (frame free) := ⟨sorted.injective,(own free).1,(own free).2,free⟩

def A : ℕ → ℝ
  | 0 => -652141
  | 1 => 2531113823/3
  | _ => 1848569361320/3

def B : ℕ → ℝ
  | 0 => 0
  | 1 => -26451334/3
  | _ => -18464785279/3

def C : ℕ → ℝ
  | 0 => 3060848
  | 1 => 690618992/3
  | _ => 98710689056/3

set_option maxHeartbeats 1600000 in
lemma evaluate (k : ℕ) (h : k<3) (i : Label) :
    moment M X Y k i=C k+A k*X i+B k*Y i := by
  have r : moment M X Y k i=response M X Y (·^k) i:=rfl
  rw [r,scatter]
  interval_cases k <;> fin_cases i <;> norm_num [radial,Strait.pull,Beam.rel,X,Y,M,A,B,C]

/-- Four distinct positive masses pass the first three moment equations
even with an attractive central first row. They fail the fourth. This is a
diagram, with no assertion that a spatial motion realizes all its data. -/
theorem sharp :
    (∀ i,0<M i) ∧ Function.Injective M ∧
    (∀ i,moment M X Y 0 i=3060848-652141*X i) ∧
    Lower M X Y (frame free) 3 ∧ ¬Lower M X Y (frame free) 4 := by
  have p (i : Label) : 0<M i := by fin_cases i <;> norm_num [M]
  have q : Function.Injective M := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [M]
  refine ⟨p,q,fun i=>?_,?_,?_⟩
  · rw [evaluate 0 (by decide)]
    simp [A,B,C,sub_eq_add_neg]
  · intro k hk
    apply plot.xGood.both plot.yGood (p:=A k) (r:=B k)
    intro i j
    rw [evaluate k hk,evaluate k hk]
    ring
  intro g
  exact absurd (q (reflection plot g p (Equiv.refl Label) sorted).2.2.1) (by decide)

end Example

end LineMoment
