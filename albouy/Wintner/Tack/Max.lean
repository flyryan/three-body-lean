module

public import Tack.Model

@[expose] public section
noncomputable section
namespace Tack
open Set Filter Topology Polynomial

open Four Horizon
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {a b c d i j : Label} {g h : ℝ}

structure Top (X Y : Label → ℝ) (g : ℝ) : Prop where
  acts : active X Y g
  positive : 0<g
  bound : ∀ i j, size X Y i j ≤g

lemma Diagram.maximal (D : Diagram m X Y) : ∃ g, Top X Y g := by
  obtain ⟨a,b,f⟩ := D.varied
  have t : ∃ i j,Y i≠Y j ∧ X i≠X j := by
    by_contra! h
    have same (i : Label) : X i=X a := by
      by_cases d : Y i=Y a
      · exact (h i b (d ▸ f)).trans (h a b f).symm
      exact h _ _ d
    exact D.wide 0 (fun i j=>by rw [same i, same j, sub_self, zero_mul])
  obtain ⟨i,j,m,n⟩ := t
  obtain ⟨⟨u,v⟩,_,b⟩ := Finset.exists_max_image Finset.univ
    (fun x : Label × Label=>size X Y x.1 x.2) Finset.univ_nonempty
  have w (k l : Label) : size X Y k l≤size X Y u v := b (k,l) (Finset.mem_univ _)
  have G : 0<size X Y u v := lt_of_lt_of_le
    (div_pos (abs_pos.mpr (sub_ne_zero.mpr n)) (abs_pos.mpr (sub_ne_zero.mpr m))) (w i j)
  have v : Y u≠Y v := by
    intro f
    simp [size,f] at G
  exact ⟨_,⟨_,_,v,rfl⟩,G,w⟩

lemma Top.limit (G : Top X Y g) (f : Y a<Y b) :
    |X a-X b|≤ g*(Y b-Y a) := by
  have d := (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr f.ne))).mp (G.bound a b)
  rwa [abs_sub_comm (Y a),abs_of_pos (sub_pos.mpr f)] at d

lemma Top.between (G : Top X Y g) (l : Y a<Y b) (h : Y b<Y c) (e : Edge X Y g a c) :
    Edge X Y g a b ∧ Edge X Y g b c := by
  have p := e.scale
  rw [abs_sub_comm (Y a),abs_of_pos (sub_pos.mpr (l.trans h))] at p
  have t := abs_sub_le (X a) (X b) (X c)
  have r := G.limit l
  have s := G.limit h
  refine ⟨⟨l.ne,?_⟩,⟨h.ne,?_⟩⟩
  · unfold size
    rw [abs_sub_comm (Y a),abs_of_pos (sub_pos.mpr l)]
    exact (div_eq_iff (sub_pos.mpr l).ne').mpr (by linarith)
  unfold size
  rw [abs_sub_comm (Y b),abs_of_pos (sub_pos.mpr h)]
  exact (div_eq_iff (sub_pos.mpr h).ne').mpr (by linarith)

end Tack
