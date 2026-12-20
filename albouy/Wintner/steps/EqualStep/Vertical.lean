module

public import EqualStep.Leading

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

namespace Vertical

def base : Site := ⟨2^160,[5,5,4,5]⟩
def C (b y : Wire) : Data := ⟨times base (unit base 5) (unit base 1),unit base 5,b,constant base 0,constant base 1,y,unit base 500⟩
def x := C (unit base 25) (unit base 100)
def y := C (constant base 0) (unit base 100)
def z := C (constant base 0) (mono base 0 (-115) 204)
def E := x.right
def F := mulQ base (-595) 12 (times base E x.shear)
def row5 := mulQ base (-35) 576 (times base E (total (scale base 204 x.pitch) (constant base 115)))
def M := mulQ base (-7) 1728 (times base (times base E x.mass)
    (total (scale base 1878 (unit base 1)) (constant base 30235)))

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
lemma coeff4 : expected base x 2 F=true := by decide +kernel
lemma coeff5 : expected base y 3 row5=true := by decide +kernel
lemma coeff6 : expected base z 4 M=true := by decide +kernel

lemma gen (r a β p w : ℝ) (b y : Wire)
    (l : Sound base [r,a,β,p,w] b β) (k : Sound base [r,a,β,p,w] y p) :
    Given base [r,a,β,p,w] (C b y) r a β 0 1 p w := by
  refine ⟨Sound.multiply ?_ ?_,?_,l,Sound.zero _ _,Sound.unit _ _,k,?_⟩
  all_goals
    try simp only [C]
    apply (generator _ _ _).congr
    norm_num [base,tag]

theorem excluded {L' : Label→ps} (h : Script r a β 0 1 p w J P L' N)
    (ha : a≠0) (hr : 0<r) : False := by
  have d : Given base [r,a,β,p,w] x r a β 0 1 p w := by
    apply gen <;> apply (generator _ _ _).congr <;> norm_num [base,tag]
  have u := d.force_zero h ((d.right.multiply d.shear).fraction (-595) 12) coeff4
  have b:β=0:=(mul_eq_zero.mp ((mul_eq_zero.mp u).resolve_left
    (by norm_num))).resolve_left (mul_ne_zero ha hr.ne')
  subst β
  have g : Given base [r,a,0,p,w] y r a 0 0 1 p w := by
    apply gen _ _ _ _ _ _ _ (Sound.zero _ _)
    apply (generator _ _ _).congr
    norm_num [base,tag]
  have v:=g.force_zero h ((g.right.multiply ((g.pitch.scaleBy
    204).add (const _ _ 115))).fraction (-35) 576) coeff5
  have k:=(mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_left
    (by norm_num))).resolve_left (mul_ne_zero ha hr.ne')
  norm_num at k
  have eq : p= -115/204 := by linarith
  subst p
  have f : Given base [r,a,0,-115/204,w] z r a 0 0 1 (-115/204) w := by
    apply gen _ _ _ _ _ _ _ (Sound.zero _ _)
    simpa [tag_zero] using atom base [r,a,0,-115/204,w] 0 (-115) 204
  have hr₀ : Sound base [r,a,0,-115/204,w] (unit base 1) r := by
    apply (generator _ _ _).congr;norm_num [base,tag]
  have l:=f.force_zero h (((f.right.multiply f.mass).multiply
    ((hr₀.scaleBy 1878).add (const _ _ 30235))).fraction (-7) 1728) coeff6
  have q:=(mul_eq_zero.mp ((mul_eq_zero.mp l).resolve_left
    (by norm_num))).resolve_left (mul_ne_zero (mul_ne_zero ha hr.ne') ha)
  norm_num at q
  linarith

end Vertical

end EqualStep.Pack
