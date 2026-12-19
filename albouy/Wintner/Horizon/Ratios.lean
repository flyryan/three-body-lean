module

public import Horizon.Bundle

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

def slant (y z : V ℝ) (p : Axis.Edge) := jump z p.1 p.2/jump y p.1 p.2
def scaleG (k : ℝ) (g : Profile) := spine k g/width k g

lemma compare_width {a b c d h r : ℝ} (n : h≠0) (l : a≠0) (v : c≠0)
    (e : h*((r*b)^2+a^2)=b^2) (f : h*((r*d)^2+c^2)=d^2) :
    (b/a)^2=(d/c)^2 := by
  have t : 1-h*r^2≠0 := by
    intro bad
    apply mul_ne_zero n (pow_ne_zero 2 l)
    linear_combination e + b^2*bad
  field_simp
  apply mul_left_cancel₀ t
  linear_combination a^2*f-c^2*e

lemma Marks.signed (h : Marks m u x y z k) (mg : mixed g)
    {p q : Axis.Edge} (v : chart m u p.1 p.2=g) (w : chart m u q.1 q.2=g) :
    slant y z p=slant y z q ∨ slant y z p= -slant y z q := by
  have e := h.second p.1 p.2
  have f := h.second q.1 q.2
  rw [v,h.length,h.scale v mg] at e
  rw [w,h.length,h.scale w mg] at f
  have n : 0<width k g := by unfold width; unfold mixed at mg; nlinarith [sq_nonneg (k+g.1)]
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  exact compare_width n.ne' ((h.straddle _ _).mp (v.symm ▸ mg)).1
    ((h.straddle _ _).mp (w.symm ▸ mg)).1 e f

lemma Marks.slant_ratio (h : Marks m u x y z k) (mg : mixed g)
    {p : Axis.Edge} (v : chart m u p.1 p.2=g) :
    slant y x p=scaleG k g*slant y z p := by
  rw [slant,slant,h.scale v mg,mul_div_assoc,scaleG]

lemma proj_line (C : Clock) (m : Label → ℝ) (x y z : V ℝ) (p : Axis.Edge) :
    Axis.X (fixedB C m y) (sweep C m x z) p=line C (slant y x p) (slant y z p) := by
  rw [Axis.X,←Axis.proj_reverse,Axis.proj,germ_gap]
  simp only [sweep,line,slant,map_sub,←beam_gap m, map_div₀]
  ring

lemma abs_embed (C : Clock) (a : ℝ) : |C.embed a|=C.embed |a| := by
  rcases le_total 0 a with e|e
  · rw [abs_of_nonneg e,abs_of_nonneg (by simpa using (ordered C).monotone e)]
  · rw [abs_of_nonpos e,abs_of_nonpos (by simpa using (ordered C).monotone e),map_neg]

def cost (m : Label → ℝ) (y : V ℝ) (p : Axis.Edge) := m p.1*m p.2/|jump y p.1 p.2|

lemma read_cost (C : Clock) (m : Label → ℝ) (y : V ℝ) (p : Axis.Edge) :
    Axis.Wt (C.embed ∘ m) (fixedB C m y) p=C.embed (cost m y p) := by
  simp only [Axis.Wt,Axis.share,Function.comp_apply,cost,map_div₀,map_mul]
  rw [abs_sub_comm,germ_gap,abs_embed]

end Horizon
