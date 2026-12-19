module

public import Chords.Stencil

/-! The coordinate lists are rational. They descend along any field embedding. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F]
  {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

variable {K : Type} [Field K] (φ : F →+* K)

theorem Square.down (p : Square (φ ∘ m) (φ ∘ x) (φ ∘ y) a b c d) :
    Square m x y a b c d := by
  obtain ⟨ax,ay,bx,by0,cx,cy,dx,dy,ac,bd,labels⟩ := p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try exact φ.injective (by assumption)
  all_goals try apply φ.injective; simp only [map_zero,map_one]; assumption
  intro i
  rcases labels i with t|t|t|t|⟨u,v⟩
  · exact .inl t
  · exact .inr (.inl t)
  · exact .inr (.inr (.inl t))
  · exact .inr (.inr (.inr (.inl t)))
  exact .inr (.inr (.inr (.inr ⟨φ.injective (by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using u),
    φ.injective (by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using v)⟩)))

theorem Crown.down {o : ι} (p : Crown (φ ∘ m) (φ ∘ x) (φ ∘ y) a b c d e f o) :
    Crown m x y a b c d e f o := by
  obtain ⟨ax,ay,bx,by0,cx,cy,dx,dy,ex,ey,fx,fy,ox,oy,mb,mc,md,me,mf,mo,labels⟩ := p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,labels⟩
  all_goals apply φ.injective
  all_goals try assumption
  all_goals simp only [map_one,map_zero,map_ofNat,map_mul,map_div₀]; assumption

theorem Design.rational {X Y : ι → K} (p : Design (φ ∘ m) X Y a b c) :
    ∃ x y : ι → F, Design m x y a b c ∧ X=φ ∘ x ∧ Y=φ ∘ y := by
  have each (i : ι) : ∃ s t : F, X i=φ s ∧ Y i=φ t := by
    rcases p.form with ⟨d,h⟩|⟨d,e,f,o,h⟩
    · rcases h.labels i with rfl|rfl|rfl|rfl|⟨u,v⟩
      · exact ⟨1,0,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.ax,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.ay⟩
      · exact ⟨0,0,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.bx,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.by0⟩
      · exact ⟨0,1,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.cx,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.cy⟩
      · exact ⟨1,1,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.dx,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.dy⟩
      · exact ⟨1/2,1/2,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using u,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using v⟩
    · rcases h.labels i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨1,0,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.ax,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.ay⟩
      · exact ⟨0,0,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.bx,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.by0⟩
      · exact ⟨0,1,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.cx,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.cy⟩
      · exact ⟨2,1,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.dx,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.dy⟩
      · exact ⟨1,2,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.ex,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.ey⟩
      · exact ⟨2,2,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.fx,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.fy⟩
      · exact ⟨1,1,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.ox,by simpa only [map_zero,map_one,map_ofNat,map_div₀,Function.comp_apply] using h.oy⟩
  choose x y h using each
  have X0 : X=φ ∘ x := funext fun i => (h i).1
  have Y0 : Y=φ ∘ y := funext fun i => (h i).2
  subst X Y
  refine ⟨x,y,⟨fun i j e f => p.unique (congrArg φ e) (congrArg φ f),?_⟩,rfl,rfl⟩
  rcases p.form with ⟨d,s⟩|⟨d,e,f,o,s⟩
  · exact .inl ⟨d,s.down φ⟩
  exact .inr ⟨d,e,f,o,s.down φ⟩

end Chords
