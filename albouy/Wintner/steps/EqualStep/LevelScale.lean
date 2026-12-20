module

public import EqualStep.LevelRows
public import EqualStep.LevelLast

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

namespace Level

def homogenize (s : Site) (x y m u d : Wire) (aa ab ac ad ae af : Grid) :=
  let f:=mat s x y
  total (times s (power s d 2) (f aa))
    (total (times s m (total (times s d (f ab)) (times s m (f ad))))
      (times s u (total (total (times s d (f ac)) (times s m (f ae))) (times s u (f af)))))

lemma scale_ok {x y m u d : Wire} {D : ℝ}
    (i : Sound s X x t) (j : Sound s X y r)
    (b : Sound s X d D) (c : Sound s X m (a*D)) (p : Sound s X u (w*D))
    (aa ab ac ad ae af : Grid) :
    Sound s X (homogenize s x y m u d aa ab ac ad ae af)
      (D^2*form t r a w aa ab ac ad ae af) := by
  have v:=((b.power 2).multiply (i.mat j aa)).add
    ((c.multiply ((b.multiply (i.mat j ab)).add (c.multiply (i.mat j ad)))).add
      (p.multiply (((b.multiply (i.mat j ac)).add (c.multiply (i.mat j ae))).add
        (p.multiply (i.mat j af)))))
  apply v.congr
  unfold form
  ring

/-- Row nine is linear in the last input. Retaining that degree lets us
proceed even at a zero of either coefficient of the two preceding rows. -/
def semi (s : Site) (x y m u d z : Wire) (aa ab ac ad ae : Grid) :=
  let f:=mat s x y
  total (times s z (total (times s (power s d 2) (f aa))
    (times s m (total (times s d (f ab)) (times s m (f ad))))))
    (times s u (total (times s d (f ac)) (times s m (f ae))))

lemma semi_ok {x y m u d z : Wire} {D B : ℝ}
    (i : Sound s X x t) (j : Sound s X y r)
    (b : Sound s X d D) (k : Sound s X z B)
    (c : Sound s X m (a*D)) (p : Sound s X u (w*(D*B)))
    (aa ab ac ad ae : Grid) :
    Sound s X (semi s x y m u d z aa ab ac ad ae) (D^2*B*form t r a w aa ab ac ad ae []) := by
  have v:=(k.multiply (((b.power 2).multiply (i.mat j aa)).add
    (c.multiply ((b.multiply (i.mat j ab)).add (c.multiply (i.mat j ad)))))).add
    (p.multiply ((b.multiply (i.mat j ac)).add (c.multiply (i.mat j ae))))
  apply v.congr
  have h : eval t r [] = 0 := rfl
  simp only [form,h]
  ring

namespace Clear
def panel : Site := ⟨2^520,[34]⟩
def x := unit panel 1
def y := unit panel 34
def coeff := mat panel x y
def common := times panel (coeff j7v10) (coeff j8v01)
def linear := neg (times panel (coeff j7v00) (coeff j8v01))
def remnant := sub (times panel (coeff j7v00) (coeff j8v10))
  (times panel (coeff j8v00) (coeff j7v10))
def block := homogenize panel x y linear (coeff lifted) common

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

theorem c8 : vanishes panel (sub (coeff lifted) remnant)=true := by decide +kernel

theorem c9 : vanishes panel (sub
    (semi panel x y (neg (coeff j7v00)) (coeff lifted) (coeff j7v10) (coeff j8v01)
      j9v00 j9v10 j9v01 j9v20 j9v11)
    (scale panel penScalar (coeff pen)))=true :=
  by decide +kernel

theorem c10 : vanishes panel (sub
    (block j10v00 j10v10 j10v01 j10v20 j10v11 j10v02)
    (scale panel lastScalar (coeff last)))=true :=
  by decide +kernel
end Clear
end Level

end EqualStep.Pack
