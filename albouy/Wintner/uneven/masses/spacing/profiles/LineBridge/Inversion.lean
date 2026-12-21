module

public import LineBridge.Frame

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open LineJet Beam

lemma Site.line (g : Site U V) (y : Label→ℝ) (i : Label) :
    y i-y 0=X U V i*column U V y .first + T U V i*column U V y .second+
      Z U V i*column U V y .third := by
  have s:=size_pos g.left g.pos
  have p:=g.xp_ne
  have b:=g.bump_pos
  have f:=g.depth_ne
  rcases labels i with rfl|rfl|rfl|rfl <;>
    simp only [X,column,triple,LineBridge.shift,defect,T,tip,Z,Y,endVec,measure,W,
      LineMoment.weights,Matrix.cons_val] <;> field_simp <;> ring

lemma Site.edge (g : Site U V) (y : Label→ℝ) (i j : Label) :
    y j-y i=(X U V j-X U V i)*column U V y .first +
      (T U V j-T U V i)*column U V y .second+(Z U V j-Z U V i)*column U V y .third := by
  linear_combination g.line y j-g.line y i

lemma Site.separate (g : Site U V) : StrictMono (X U V) := by
  have p:=g.left
  have c:=g.pos
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num [X] <;> linarith

lemma Site.relative (g : Site U V) (y : Label→ℝ) (i j : Label) :
    y j-y i=(X U V j-X U V i)*
      lin (column U V y) (rel (X U V) (T U V) i j) (rel (X U V) (Z U V) i j) := by
  by_cases e : i=j
  · simp [e]
  have h := sub_ne_zero.mpr (g.separate.injective.ne (Ne.symm e))
  rw [g.edge y,lin,rel,rel]
  field_simp

lemma linearity (y x : Label→ℝ) (a : ℝ) :
    column U V (a • y+x)=a • column U V y+column U V x := by
  funext i
  exact (map_add (view U V i) _ _).trans (congrArg (·+view U V i x) (map_smul (view U V i) a y))

lemma zero : column U V 0=0 := by funext i;exact map_zero (view U V i)

lemma common (a : ℝ) : column U V (fun _ => a)=0 := by
  funext i
  cases i <;>
    simp only [column,triple,LineBridge.shift,defect,measure,W,LineMoment.weights,
      Matrix.cons_val,Pi.zero_apply] <;> ring

end LineBridge
