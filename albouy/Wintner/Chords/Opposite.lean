module

public import Chords.Stencil

/-! Central inversion on the list of labels. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F]
  {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}


structure Opposite (m x y : ι→F) (r : F) (σ : Equiv.Perm ι) : Prop where
  weight : ∀ i,m (σ i)=m i
  first : ∀ i,x (σ i)+x i=r
  second : ∀ i,y (σ i)+y i=r

variable {σ : Equiv.Perm ι} {o : ι}

theorem Opposite.exists_of_rows (h : Unique x y)
    (g : ∀ i, ∃ j, m j=m i ∧ x j+x i=r ∧ y j+y i=r) :
    ∃ σ,Opposite m x y r σ := by
  choose p hp using g
  have inv : Function.Involutive p := by
    intro i
    exact h (add_right_cancel ((hp (p i)).2.1.trans ((hp i).2.1.symm.trans (add_comm _ _))))
      (add_right_cancel ((hp (p i)).2.2.trans ((hp i).2.2.symm.trans (add_comm _ _))))
  exact ⟨⟨p,p,inv,inv⟩,fun i => (hp i).1,fun i => (hp i).2.1,fun i => (hp i).2.2⟩

theorem Opposite.apply (p : Opposite m x y r σ) (h : Unique x y)
    (u : x j+x i=r) (v : y j+y i=r) : σ i=j :=
  h (add_right_cancel ((p.first i).trans u.symm)) (add_right_cancel ((p.second i).trans v.symm))

theorem Square.opposite [CharZero F] (p : Square m x y a b c d) (h : Unique x y) :
    ∃ σ,Opposite m x y 1 σ := by
  refine Opposite.exists_of_rows h fun i => ?_
  rcases p.labels i with rfl|rfl|rfl|rfl|⟨u,v⟩
  · exact ⟨c,p.massAC.symm,by rw [p.cx,p.ax,zero_add],by rw [p.cy,p.ay,add_zero]⟩
  · exact ⟨d,p.massBD.symm,by rw [p.dx,p.bx,add_zero],by rw [p.dy,p.by0,add_zero]⟩
  · exact ⟨a,p.massAC,by rw [p.ax,p.cx,add_zero],by rw [p.ay,p.cy,zero_add]⟩
  · exact ⟨b,p.massBD,by rw [p.bx,p.dx,zero_add],by rw [p.by0,p.dy,zero_add]⟩
  exact ⟨i,rfl,by rw [u];norm_num,by rw [v];norm_num⟩

theorem Crown.opposite (p : Crown m x y a b c d e f o) (h : Unique x y) :
    ∃ σ,Opposite m x y 2 σ := by
  refine Opposite.exists_of_rows h fun i => ?_
  rcases p.labels i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨e,p.me,by rw [p.ex,p.ax,one_add_one_eq_two],by rw [p.ey,p.ay,add_zero]⟩
  · exact ⟨f,p.mf.trans p.mb.symm,by rw [p.fx,p.bx,add_zero],by rw [p.fy,p.by0,add_zero]⟩
  · exact ⟨d,p.md.trans p.mc.symm,by rw [p.dx,p.cx,add_zero],by rw [p.dy,p.cy,one_add_one_eq_two]⟩
  · exact ⟨c,p.mc.trans p.md.symm,by rw [p.cx,p.dx,zero_add],by rw [p.cy,p.dy,one_add_one_eq_two]⟩
  · exact ⟨a,p.me.symm,by rw [p.ax,p.ex,one_add_one_eq_two],by rw [p.ay,p.ey,zero_add]⟩
  · exact ⟨b,p.mb.trans p.mf.symm,by rw [p.bx,p.fx,zero_add],by rw [p.by0,p.fy,zero_add]⟩
  exact ⟨i,rfl,by rw [p.ox,one_add_one_eq_two],by rw [p.oy,one_add_one_eq_two]⟩

end Chords
