module

public import LineMoment.Mirror
public import Strait.Interpolate

@[expose] public section
noncomputable section
namespace LineMoment
open Four
open scoped Matrix Classical
variable {u v p q : ℝ} {m X Y Z : Label → ℝ}
open Beam Strait
variable {d t a b : ℝ} {w : Label→ℝ}

def notLine (X Y : Label→ℝ) := ¬∃ a : ℝ,∀ i j,Y i-Y j=a*(X i-X j)

/-- The first spacing d is kept in the physical slope calculation. -/
structure Chart (X Y : Label→ℝ) (u v p q d t : ℝ) : Prop extends Shape u v p q where
  hd : 0<d
  x1 : X 1-X 0=d
  x2 : X 2-X 0=d*(1+u)
  x3 : X 3-X 0=d*(1+u+v)
  y1 : Y 1-Y 0=d*t
  y2 : Y 2-Y 0=d*((1+u)*t+p)
  y3 : Y 3-Y 0=d*((1+u+v)*t+q)

lemma chart (s : StrictMono X) (n : notLine X Y) :
    ∃ u v p q d t, Chart X Y u v p q d t := by
  let d := X 1-X 0
  let t := (Y 1-Y 0)/d
  let u := (X 2-X 1)/d
  let v := (X 3-X 2)/d
  let p := (Y 2-Y 0)/d-(1+u)*t
  let q := (Y 3-Y 0)/d-(1+u+v)*t
  have hd : 0<d:=sub_pos.mpr (s (by decide))
  have hu : 0<u:=div_pos (sub_pos.mpr (s (by decide))) hd
  have hv : 0<v:=div_pos (sub_pos.mpr (s (by decide))) hd
  have h2 : X 2-X 0=d*(1+u) := by
    rw [mul_add,mul_one,show d*u=X 2-X 1 from mul_div_cancel₀ _ hd.ne']
    unfold d
    ring
  have h3 : X 3-X 0=d*(1+u+v) := by
    rw [mul_add,←h2,show d*v=X 3-X 2 from mul_div_cancel₀ _ hd.ne']
    ring
  have t1 : Y 1-Y 0=d*t:=(mul_div_cancel₀ _ hd.ne').symm
  have t2 : Y 2-Y 0=d*((1+u)*t+p) := by
    rw [show (1+u)*t+p=(Y 2-Y 0)/d by unfold p;ring,mul_div_cancel₀ _ hd.ne']
  have t3 : Y 3-Y 0=d*((1+u+v)*t+q) := by
    rw [show (1+u+v)*t+q=(Y 3-Y 0)/d by unfold q;ring,mul_div_cancel₀ _ hd.ne']
  refine ⟨u,v,p,q,d,t,⟨hu,hv,?_⟩,hd,rfl,h2,h3,t1,t2,t3⟩
  by_contra w
  push Not at w
  suffices h : ∀ i,Y i-Y 0=t*(X i-X 0) by
    apply n
    exact ⟨t,fun i j=>by linear_combination h i-h j⟩
  intro i
  fin_cases i
  · simp
  · exact t1.trans (mul_comm d t)
  · change Y 2-Y 0=t*(X 2-X 0)
    rw [t2,h2,w.1]
    ring
  · change Y 3-Y 0=t*(X 3-X 0)
    rw [t3,h3,w.2]
    ring

def apply₄ (w Z : Label→ℝ) := w 0*Z 0+w 1*Z 1+w 2*Z 2+w 3*Z 3

lemma Chart.annihilate (h : Chart X Y u v p q d t) (k : Comb X Y Z a b) :
    apply₄ (weights u v p q) Z=0 := by
  have i:=k 1 0
  have j:=k 2 0
  have l:=k 3 0
  rw [h.x1,h.y1] at i
  rw [h.x2,h.y2] at j
  rw [h.x3,h.y3] at l
  simp only [apply₄,weights,Matrix.cons_val]
  linear_combination ((1+u)*q-(1+u+v)*p)*i - q*j + p*l

end LineMoment
