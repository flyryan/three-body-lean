module

public import LineZero.Units

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open LineSign LineJet LineBridge LinePencil
open LineSign.Pencil (atPoint)
variable {a b c d i j ρ ν : ℝ}


variable {D η δ τ : ℝ}

local notation "X₀" => (LinePencil.X a b)
local notation "T₀" => (LineBridge.T a b)
local notation "M₀" => (gravity (LineBridge.mass a b) X₀)

lemma along (g : LineBridge.Site a b) (e : LineBridge.Units m X Y a b D τ ν η δ)
    (h : X 0=0) (p : Y 0=0) (q : Y 1=0)
    {r : ℝ} (z : gravity m X Y=r • X + (-n) • Y) :
    n=η/D^3*atPoint a b Pencil.n := by
  rw [rescale e,ordinates e p q,map_smul] at z
  have j:=congrArg (view a b .second) z
  have xe : view a b .second X=0:=by
    rw [locations e h,map_smul,show view a b .second X₀=0 from congrFun X_col .second,smul_zero]
  have te : view a b .second T₀=1:=congrFun g.T_col .second
  have me : view a b .second (M₀ T₀)= -atPoint a b Pencil.n:=
    congrFun (response_t g) .second
  simp only [map_add,map_smul,xe,te,me,smul_eq_mul,mul_one,mul_zero,zero_add] at j
  apply mul_right_cancel₀ (mul_ne_zero e.d.ne' e.bend)
  linear_combination j

lemma away (g : LineBridge.Site a b) (e : LineBridge.Units m X Y a b D τ ν η δ)
    (h : X 0=0) (p : Y 0=0) (q : Y 1=0) (c : bracket X Y Z≠0) :
    column a b Z .third≠0 := by
  intro w
  have u:=g.xp_ne
  have v:=g.tip_ne
  have j:=g.depth_ne
  have t:=volume_map (U:=a) (V:=b) X₀ T₀ Z
  rw [X_col,g.T_col] at t
  simp only [LineJet.volume,triple,w,one_mul,mul_zero,zero_mul,sub_zero,zero_sub,
    add_zero] at t
  have o:bracket X₀ T₀ Z=0:=(mul_eq_zero.mp t.symm).resolve_left (div_ne_zero u
    (mul_ne_zero v j))
  apply c
  rw [locations e h,ordinates e p q,bracket_scale₁,bracket_scale₂,o,mul_zero,mul_zero]

lemma dominates (z : LinePencil.Choice m X Y a b i j D τ)
    (p : X 0=0) (q : Y 0=0) (r : Y 1=0)
    (h : LinePencil.contracts m X l) (d : bracket X Y Z≠0)
    {p₁ p₂ : ℝ} (h₁ : gravity m X Y=p₁ • X + (-n) • Y)
    (h₂ : gravity m X Z=p₂ • X + (-k) • Z) : 12*(n+l)<47*k := by
  have g:=from_choice z
  obtain ⟨η,δ,e⟩:=units (ν:=l/2) z (by rwa [show 2*(l/2)=l by ring])
  have law : l=η/D^3*atPoint a b Pencil.l:=by
    have t:=e.d
    field_simp
    linear_combination -e.law
  rw [along g e p q r h₁,across g e p h₂ (away g e p q r d),law]
  have f:=mul_lt_mul_of_pos_left (strict_gap g.left g.pos) (div_pos e.ml (pow_pos e.d 3))
  linarith

end LineZero
