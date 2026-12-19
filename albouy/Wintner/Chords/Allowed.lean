module

public import Chords.Count

/-! Descriptions using only the mass list. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


def Pairs (m : ι→ℝ) : Prop :=
  ∃ a b c d,[a,b,c,d].Nodup ∧ m a=m c ∧ m b=m d ∧
    ∀ i j,i∉[a,b,c,d] → j∉[a,b,c,d] → i=j

def Six (m : ι→ℝ) : Prop :=
  ∃ a b c d e f o, [a,b,c,d,e,f,o].Nodup ∧
    m b=m a ∧ m c=m a ∧ m d=m a ∧ m e=m a ∧ m f=m a ∧ m o=7*m a/4 ∧
    ∀ i,i=a ∨ i=b ∨ i=c ∨ i=d ∨ i=e ∨ i=f ∨ i=o

theorem Design.allowed (p : Design m x y a b c) : Pairs m ∨ Six m := by
  rcases p.form with ⟨d,h⟩|⟨d,e,f,o,h⟩
  · left
    refine ⟨a,b,c,d,?_,h.massAC,h.massBD,?_⟩
    · apply List.Nodup.of_map (fun i => x i+3*y i)
      norm_num [h.ax,h.ay,h.bx,h.by0,h.cx,h.cy,h.dx,h.dy]
    have other (i : ι) (hi : i∉[a,b,c,d]) : x i=1/2 ∧ y i=1/2 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases h.labels i with s|s|s|s|s
      · exact (hi (.inl s)).elim
      · exact (hi (.inr (.inl s))).elim
      · exact (hi (.inr (.inr (.inl s)))).elim
      · exact (hi (.inr (.inr (.inr s)))).elim
      exact s
    intro i j hi hj
    exact p.unique ((other i hi).1.trans (other j hj).1.symm)
      ((other i hi).2.trans (other j hj).2.symm)
  exact .inr ⟨a,b,c,d,e,f,o,h.distinct,h.mb,h.mc,h.md,h.me,h.mf,h.mo,h.labels⟩

theorem Square.injective (p : Square m x y a b c d)
    (l : ∀ i j,i∉[a,b,c,d] → j∉[a,b,c,d] → i=j) : Unique x y := by
  have z (i : ι) (u : x i=1/2) (v : y i=1/2) : i∉[a,b,c,d] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl)
    · rw [p.ax] at u; norm_num at u
    · rw [p.by0] at v; norm_num at v
    · rw [p.cx] at u; norm_num at u
    · rw [p.dy] at v; norm_num at v
  intro i j h k
  have t : x i+3*y i=x j+3*y j := by rw [h,k]
  rcases p.labels i with i'|i'|i'|i'|⟨u,v⟩ <;>
    rcases p.labels j with j'|j'|j'|j'|⟨r,s⟩
  all_goals try exact i'.trans j'.symm
  all_goals try exact l i j (z i u v) (z j r s)
  all_goals first
    | rw [i',j'] at t
    | rw [i',r,s] at t
    | rw [j',u,v] at t
  all_goals norm_num [p.ax,p.ay,p.bx,p.by0,p.cx,p.cy,p.dx,p.dy] at t

theorem Crown.injective (p : Crown m x y a b c d e f o) : Unique x y := by
  intro i j h k
  have z : x i+3*y i=x j+3*y j := by rw [h,k]
  rcases p.labels i with u|u|u|u|u|u|u <;>
    rcases p.labels j with v|v|v|v|v|v|v <;> rw [u,v] at z ⊢
  all_goals norm_num [p.ax,p.bx,p.cx,p.dx,p.ex,p.fx,p.ox,p.ay,p.by0,p.cy,p.dy,p.ey,p.fy,p.oy] at z

end Chords
