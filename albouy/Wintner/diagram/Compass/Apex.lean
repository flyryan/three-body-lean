module

public import Compass.Graph

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
lemma edge_comm (u : Row Label ℝ) (i j : Label) : edge u i j=edge u j i := by
  rw [edge,edge,←len_sq,←len_sq,len_sub]

lemma edge_eq_zero : edge u i j=0 ↔ u i=u j := by
  constructor
  · intro h
    by_contra a
    exact (dot_pos (sub_ne_zero.mpr a)).ne' h
  intro h
  rw [edge,h,sub_self,zero_dotProduct]

lemma edge_match : edge u i k=edge u j l ↔ len (u i-u k)=len (u j-u l) := by
  exact ⟨fun h=>congrArg root h,fun h=>by rw [edge,edge,←len_sq,←len_sq,h]⟩

lemma duplicate (a : All i j k l) (h : u j=u i)
    (p : (u k-u i) ⨯₃ (u l-u i)≠0)
    (b : u (σ i)=u (σ j)) : u (σ i)=u i ∧ u (σ j)=u i := by
  have z : u k≠u l := fun e=>p (by rw [e,cross_self])
  have t : σ i≠σ j := fun e=>a.ij (σ.injective e)
  suffices f : u (σ i)=u i from ⟨f,b.symm.trans f⟩
  rcases a.cases (σ i) with w|w|w|w
  · rw [w]
  · rw [w,h]
  · rcases a.cases (σ j) with s|s|s|s
    · exact b.trans (congrArg u s)
    · exact b.trans ((congrArg u s).trans h)
    · exact (t (w.trans s.symm)).elim
    · rw [w,s] at b
      exact (z b).elim
  rcases a.cases (σ j) with s|s|s|s
  · exact b.trans (congrArg u s)
  · exact b.trans ((congrArg u s).trans h)
  · rw [w,s] at b
    exact (z b.symm).elim
  exact (t (w.trans s.symm)).elim

/-- No order is imposed on the relabeling, but a different velocity must move. -/
def Moves (m : Label → ℝ) (u : Row Label ℝ) :=
  ∃ σ : Equiv.Perm Label, (∃ i,u (σ i)≠u i) ∧ (∀ i,m (σ i)=m i) ∧
    ∀ i j,len (u (σ i)-u (σ j))=len (u i-u j)

lemma Pass.moves (a : Pass m u) : Moves m u := by
  obtain ⟨_,σ,h,_,g,p⟩:=a
  exact ⟨σ,h,g,fun i j=>edge_match.mp (p i j)⟩

lemma exchange (a : All i j k l) (h : u j=u i)
    (p : (u k-u i) ⨯₃ (u l-u i)≠0) (s : Moves m u) :
    m k=m l ∧ len (u k-u i)=len (u l-u i) := by
  obtain ⟨σ,⟨r,t⟩,hm,z⟩:=s
  have he (k l : Label) :=edge_match.mpr (z k l)
  have b:=duplicate a h p (σ:=σ)
    (edge_eq_zero.mp ((he i j).trans (edge_eq_zero.mpr h.symm)))
  have c : u (σ k)≠u i := by
    intro w
    have q := edge_eq_zero.mp (he k i |>.symm.trans (edge_eq_zero.mpr (w.trans b.1.symm)))
    exact p (by rw [q,sub_self];simp)
  have d : u (σ l)≠u i := by
    intro w
    have q := edge_eq_zero.mp (he l i |>.symm.trans (edge_eq_zero.mpr (w.trans b.1.symm)))
    exact p (by rw [q,sub_self];simp)
  have o : σ k=l := by
    rcases a.cases (σ k) with w|w|w|w
    · exact (c (congrArg u w)).elim
    · exact (c ((congrArg u w).trans h)).elim
    · have q : σ l=l := by
        rcases a.cases (σ l) with g|g|g|g
        · exact (d (congrArg u g)).elim
        · exact (d ((congrArg u g).trans h)).elim
        · exact (a.kl (σ.injective (w.trans g.symm))).elim
        exact g
      exfalso
      apply t
      rcases a.cases r with z|z|z|z <;> rw [z] <;> simp only [b.1,b.2,h,w,q]
    exact w
  have y := edge_match.mp (he k i).symm
  rw [o,b.1] at y
  exact ⟨(hm k).symm.trans (congrArg m o),y⟩

end Compass
