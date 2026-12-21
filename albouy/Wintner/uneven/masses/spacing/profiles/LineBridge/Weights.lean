module

public import LineBridge.Reduce
public import LinePencil.Physical

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

variable {D t p q ν : ℝ} {m x y : Label→ℝ}

structure Units (m x y : Label→ℝ) (U V D t ν η δ : ℝ) : Prop where
  d : 0<D
  ml : 0<η
  bend : δ≠0
  weights : ∀ i,m i=η*mass U V i
  law : η*atPoint U V Pencil.l=2*ν*D^3
  sites : ∀ i,x i-x 0=D*X U V i
  rates : ∀ i,y i-y 0=D*(t*X U V i+δ*T U V i)

lemma from_choice (e : Choice m x y U V p q D t) : Site U V :=
  ⟨e.hu,e.stretch,e.alive⟩

lemma units (e : Choice m x y U V p q D t) (h : contracts m x (2*ν)) :
    ∃ η δ,Units m x y U V D t ν η δ := by
  have g:=from_choice e
  have b:=g.bump_pos
  have z:=size_pos g.left g.pos
  have l:=g.scale_pos
  obtain ⟨ρ,c,w⟩:=e.masses
  obtain ⟨r,k,w₀,w₁⟩:=e.angle
  refine ⟨ρ*scale U V/size U V^3,r*bump U V/size U V,e.hd,by positivity,
    div_ne_zero (mul_ne_zero k b.ne') z.ne',?_,?_,?_,?_⟩
  · intro i
    rw [w,mass]
    field_simp
  · have f:=LinePencil.central e.toChart h 0 1
    rw [force_scale w,force_scale w,e.x1] at f
    have a:=lambda (U:=U) (V:=V)
    rw [div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 3 z.ne')]
    unfold scale
    linear_combination ρ*a+size U V*f
  · intro i
    rcases labels i with rfl|rfl|rfl|rfl <;>
      simp only [X,Matrix.cons_val,sub_self,mul_zero,mul_one,e.x1,e.x2,e.x3]
  intro i
  rcases labels i with rfl|rfl|rfl|rfl <;>
    simp only [X,T,Y,Matrix.cons_val,sub_self,e.y1,e.y2,e.y3,w₀,w₁,mul_zero,mul_one,
      add_zero] <;> field_simp

end LineBridge
