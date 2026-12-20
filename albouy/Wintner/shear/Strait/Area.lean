module

public import Strait.Bound

@[expose] public section
noncomputable section
namespace Strait
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable {f g d w : ps} {E A : ι→ι→ps}
variable {b₁ b₂ b₃ : ℕ→ℝ}
variable [Fintype ι]

def slab (L : Grid ι) (P B : ι→ps) :=
  (P L.a-P L.o)*(B L.c-B L.o)-(P L.c-P L.o)*(B L.a-B L.o)

def off (L : Grid ι) (P : ι→ps) (i : ι) :=
  P i - P L.o - (P L.a-P L.o)*pc (L.p i) - (P L.c-P L.o)*pc (L.r i)

omit [Fintype ι] in
lemma off_read (L : Grid ι) (P : ι→ps) (i : ι) (n : ℕ) :
    atₚ n (off L P i) = L.err (row P n) i := by
  simp only [off,Grid.err,row,map_sub,PowerSeries.coeff_mul_C]

omit [Fintype ι] in
lemma slab_read (L : Grid ι) (P B : ι→ps) :
    atₚ 0 (slab L P B) = area L.o L.a L.c (row P 0) (row B 0) := by
  simp [slab,area,row,PowerSeries.coeff_zero_eq_constantCoeff]

omit [Fintype ι] in
lemma slab_next (L : Grid ι) (P B : ι→ps) :
    atₚ 1 (slab L P B) = area L.o L.a L.c (row P 0) (row B 1) +
      area L.o L.a L.c (row P 1) (row B 0) := by
  simp only [slab,area,row,map_sub,convolve _ _ 1,sum_range_succ,Finset.sum_range_zero,
    Nat.sub_self,Nat.sub_zero]
  ring

omit [Fintype ι] in
lemma triplet (L : Grid ι) (i : ι) (P B D : ι→ps) :
    tri (Beam.cut (pick L.o L.a L.c i) P) (Beam.cut (pick L.o L.a L.c i) B)
      (Beam.cut (pick L.o L.a L.c i) D) =
    slab L P B * off L D i - slab L D B * off L P i + slab L D P * off L B i := by
  have w (f : ι→ps) : Beam.cut (pick L.o L.a L.c i) f=
      ![f L.a-f L.o,f L.c-f L.o,f i-f L.o] := by
    funext j;fin_cases j <;> rfl
  simp only [w,tri,Matrix.vec3_dotProduct,cross_apply,Matrix.cons_val,slab,off]
  ring

lemma hold_mul (f g : ps) (h : ∀ k<N,atₚ k g=0) :
    atₚ N (f*g)=atₚ 0 f * atₚ N g := by
  rw [convolve,sum_range_succ',Nat.sub_zero,Finset.sum_eq_zero,zero_add]
  intro k hk
  have e := mem_range.mp hk
  rw [h _ (by omega),mul_zero]

lemma hold_next (f g : ps) (h : ∀ k<N,atₚ k g=0) (a : atₚ 0 f=0) :
    atₚ (N+1) (f*g)=atₚ 1 f * atₚ N g := by
  rw [convolve,sum_range_succ',sum_range_succ',a,zero_mul,add_zero,Nat.add_sub_cancel,
    Finset.sum_eq_zero,zero_add]
  intro k hk
  have e := mem_range.mp hk
  rw [h _ (by omega),mul_zero]

end Strait
