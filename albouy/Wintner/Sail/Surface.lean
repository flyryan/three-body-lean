module

public import Sail.Boundary

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

def span (L : Grid ι) (X Y : ι → ps) :=
  (X L.a-X L.o)*(Y L.c-Y L.o)-(X L.c-X L.o)*(Y L.a-Y L.o)

omit [Fintype ι] in
lemma measure {f g : ℝ → ι → ℝ} {A B : ι → ps} (L : Grid ι)
    (h : ∀ i,Head (fun t=>f t i) (A i)) (k : ∀ i,Head (fun t=>g t i) (B i)) :
    Head (fun t=>area L.o L.a L.c (f t) (g t)) (span L A B) :=
  (((h L.a).sub (h L.o)).mul ((k L.c).sub (k L.o))).sub
    (((h L.c).sub (h L.o)).mul ((k L.a).sub (k L.o)))

lemma floor (l : aligned u b y z) (h : Comb (angle u x) (angle u y) (angle (force m u) x) a b₁)
    (L : Grid ι) :
    span L (shifted m u x) (col (angle b z))=
      (1-px*pc a)*pc (area L.o L.a L.c (angle u x) (angle u y)) := by
  have w i j : shifted m u x i-shifted m u x j =
      pc (angle u x i-angle u x j)-px * pc (angle (force m u) x i-angle (force m u) x j) := by
    simp only [shifted,Pi.sub_apply,Pi.smul_apply,col,smul_eq_mul,map_sub]
    ring
  rw [span,w,w,h,h]
  simp only [col,←map_sub,l _ _]
  simp only [area,map_sub,map_add,map_mul]
  ring

lemma side (l : aligned u b y z) (h : Comb (angle u x) (angle u y) (angle (force m u) y) c d)
    (L : Grid ι) :
    span L (shifted m u y) (col (angle b z))=
      (-px*pc c)*pc (area L.o L.a L.c (angle u x) (angle u y)) := by
  have w i j : shifted m u y i-shifted m u y j =
      pc (angle u y i-angle u y j)-px * pc (angle (force m u) y i-angle (force m u) y j) := by
    simp only [shifted,Pi.sub_apply,Pi.smul_apply,col,smul_eq_mul,map_sub]
    ring
  rw [span,w,w,h,h]
  simp only [col,←map_sub,l _ _]
  simp only [area,map_sub,map_add,map_mul]
  ring

omit [Fintype ι] in
lemma identity (w : leanOn W) (L : Grid ι) (x y z : V ℝ) (i : ι) {t : ℝ} (e : 0<t) (r : ℝ) :
    let A := angle (t⁻¹ • W) x
    let B := angle (t⁻¹ • W) y
    let C := fun i=>W i ⬝ᵥ z-t*r
    L.err (angle W x) i * area L.o L.a L.c B C -
    L.err (angle W y) i * area L.o L.a L.c A C +
      (t*L.err (angle W z) i) * area L.o L.a L.c A B = 0 := by
  have h := relation L (angle W x) (angle W y) (angle W z) i
  rw [←slice,←slice,←slice,(w.slice _).vanish] at h
  simp only [area,angle,Pi.smul_apply,smul_dotProduct,smul_eq_mul,sub_sub_sub_cancel_right]
  apply mul_left_cancel₀ e.ne'
  rw [mul_zero]
  field_simp
  simp only [area,angle] at h ⊢
  linear_combination h

end Sail
