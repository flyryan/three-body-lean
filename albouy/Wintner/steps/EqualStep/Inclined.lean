module

public import EqualStep.InclinedTable
public import EqualStep.Fork
public import EqualStep.Homogeneous

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

namespace Inclined

def low (s : Site) (y : Wire) := sub (scale s 137 y) (constant s 189)
def high (s : Site) (y : Wire) := times s (sub y (constant s 2)) (sub (scale s 85 y) (constant s 33))

def body (s : Site) (x y p z : Wire) : Data :=
  let d:=high s y
  ⟨times s x (low s y),times s x d,mono s 0 1 2,d,times s d y,p,z⟩

def base (s : Site) (x y : Wire) :=
  times s (times s x y) (times s
    (times s (sub y (constant s 1)) (sub (scale s 2 y) (constant s 3)))
    (times s (power s (high s y) 3) (sub y (constant s 2))))

noncomputable def factor (a t : ℝ) := a*t*((t-1)*(2*t-3)*(bottom t ^ 3*(t-2)))

variable {x y b z : Wire} (i : Sound s X x a) (j : Sound s X y t)

include j
lemma low_ok : Sound s X (low s y) (top t) := by
  simpa only [low,top,Int.cast_ofNat] using (j.scaleBy 137).diff (const s X 189)

lemma high_ok : Sound s X (high s y) (bottom t) := by
  simpa only [high,bottom,Int.cast_ofNat] using
    (j.diff (const s X 2)).multiply ((j.scaleBy 85).diff (const s X 33))

include i
lemma body_ok (h : cutP t r=0) (l : Sound s X b p) (u : Sound s X z w) :
    Given s X (body s x y b z) r (bottom t*a) (1/2) (bottom t) (bottom t*t) p w := by
  have e : top t=bottom t*r := by unfold top bottom;unfold cutP at h;linarith
  have d:=high_ok j
  refine ⟨(i.multiply (low_ok j)).congr ?_,(i.multiply d).congr (mul_comm _ _),?_,
    d,d.multiply j,l,u⟩
  · rw [e];ring
  · simpa only [body,tag_zero,Int.cast_one,Nat.cast_ofNat,mul_one] using atom s X 0 1 2

lemma base_ok : Sound s X (base s x y) (factor a t) := by
  have f:=(j.diff (const s X 1)).multiply ((j.scaleBy 2).diff (const s X 3))
  have g:=((high_ok j).power 3).multiply (j.diff (const s X 2))
  simpa only [factor,base,Int.cast_one,Int.cast_ofNat] using (i.multiply j).multiply (f.multiply g)

omit i j in
lemma factor_ne (e : a≠0) (h : 0<r) (b : ¬(r=1 ∧ t=1)) (p : cutP t r=0) : factor a t≠0 := by
  obtain ⟨u,v,c,d⟩:=excluded h b p
  have k:t-2≠0:=left_ne_zero_of_mul d
  unfold factor
  exact mul_ne_zero (mul_ne_zero e u) (mul_ne_zero (mul_ne_zero v c)
    (mul_ne_zero (pow_ne_zero 3 d) k))

end Inclined

end EqualStep.Pack
