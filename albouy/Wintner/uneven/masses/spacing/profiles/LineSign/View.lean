module

public import LineSign.Cover
public import LineSign.Basic
public import LineSign.Panels
public import LineSign.Threshold
public import LineSign.Left

@[expose] public section
namespace LineSign

namespace Pencil
open Scheme
set_option maxHeartbeats 1900000
set_option maxRecDepth 3400

noncomputable def atPoint (U V : ℝ) (f : Scheme) := Form.val U V f.form

namespace Read
variable {U V : ℝ} {f g : Scheme} {n : ℕ}

theorem pos {d h : ℕ} {w : Window} (s : Window.gate d h w f=true)
    (q : w.Contains U V) : 0<atPoint U V f := Window.sign s q
lemma mul : atPoint U V (f*g)=atPoint U V f*atPoint U V g :=
  Form.mul_val (f:=f.form) (g:=g.form)
lemma add : atPoint U V (f+g)=atPoint U V f+atPoint U V g :=
  Form.add_val (f:=f.form) (g:=g.form)
lemma neg : atPoint U V (-f)= -atPoint U V f := Form.neg_val (f:=f.form)
lemma sub : atPoint U V (f-g)=atPoint U V f-atPoint U V g :=
  Form.sub_val (f:=f.form) (g:=g.form)
lemma pow : atPoint U V (f^n)=(atPoint U V f)^n := Form.pow_val (f:=f.form) (n:=n)
lemma number : atPoint U V (ofNat(n))=(n:ℝ) := Form.number_val (n:=n)
lemma first : atPoint U V u=U := Form.left_val
lemma second : atPoint U V v=V := Form.right_val
end Read

end Pencil

end LineSign
