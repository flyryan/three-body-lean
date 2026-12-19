module

public import Horizon.Reflect

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

/-- Single swap: + on x, minus on the other two spatial coordinates.
Double swap: minus on x, + on the other two. -/
def polarity (e : Bool) : ℝ := if e then -1 else 1

lemma polarity_sq (e : Bool) : polarity e * polarity e=1 := by
  cases e <;> norm_num [polarity]

def Choice (σ : Equiv.Perm Label) (e : Bool) :=
  ∃ i j l o, All i j l o ∧ ((σ=Equiv.swap i j ∧ e=false) ∨
    (σ=opposite i l j o ∧ e=true))

lemma Choice.moved {σ e} (s : Choice σ e) : ∃ i, σ i≠i := by
  obtain ⟨i,j,l,o,d,p|p⟩ := s
  · exact ⟨i,by rw [p.1,Equiv.swap_apply_left];exact d.ij.symm⟩
  exact ⟨i,by rw [p.1,d.mid.values.1];exact d.ij.symm⟩

structure Pattern (m : Label → ℝ) (x y z : V ℝ) (σ : Equiv.Perm Label) (e : Bool) : Prop where
  choice : Choice σ e
  mass : ∀ i,m (σ i)=m i
  base : ∀ i,beam m x (σ i)=polarity e * beam m x i
  heights : ∀ i,beam m y (σ i)= -polarity e * beam m y i
  shear : ∀ i,beam m z (σ i)=polarity e * beam m z i

lemma swap_same {a : Label → ℝ} (w : a i=a j) (t : Label) :
    a (Equiv.swap i j t)=a t := by
  by_cases g : t=i
  · rw [g,Equiv.swap_apply_left,w]
  by_cases d : t=j
  · rw [d,Equiv.swap_apply_right,w]
  rw [Equiv.swap_apply_of_ne_of_ne g d]

lemma swap_neg {a : Label → ℝ} (p : All i j l o) (w : a i= -a j)
    (v : a l=0) (b : a o=0) (t : Label) :
    a (Equiv.swap i j t)= -a t := by
  rcases p.cases t with e|e|e|e <;> rw [e] <;>
    simp [Equiv.swap_apply_of_ne_of_ne p.ik.symm p.jk.symm,
      Equiv.swap_apply_of_ne_of_ne p.il.symm p.jl.symm,w,v,b]

lemma four_neg {a : Label → ℝ} (p : All i j l o) (w : a i= -a j) (b : a l= -a o)
    (t : Label) : a (opposite i l j o t)= -a t := by
  obtain ⟨c,d,f,g⟩ := p.mid.values
  rcases p.cases t with e|e|e|e <;> rw [e] <;> simp only [c,d,f,g,w,b,neg_neg]

end Horizon
