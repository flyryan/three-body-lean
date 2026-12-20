module

public import Moor.Pole

@[expose] public section
noncomputable section
namespace Moor
open Set Filter Topology Brine Horizon Jetty
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {A B C₀ E F P Q T H : ps} {a b j c h t : ℝ}
variable {f g l z : ℝ→ℝ} {p q : Deck} {i n k m : ℕ}
structure Triple (f:ℝ→ℝ) (A B C₀:ps) : Prop where
  start : Read f A
  next : row f 1=B
  last : row f 2=C₀

abbrev Bare (f:ℝ→ℝ) (A:ps) := Triple f A 0 0

lemma row₁ (a:All f) (b:All g):
    row (fun s=>f s*g s) 1=row f 0*row g 1+row f 1*row g 0:=by
  rw [row_mul a b,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>row f i*row g j)]
  simp [Finset.sum_range_succ]
lemma row₂ (a:All f) (b:All g):
    row (fun s=>f s*g s) 2=row f 0*row g 2+row f 1*row g 1+row f 2*row g 0:=by
  rw [row_mul a b,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>row f i*row g j)]
  simp [Finset.sum_range_succ]

namespace Triple

lemma const (a:ℝ) : Bare (fun _=>a) (pc a):=
  ⟨Brine.fixed a,constant a (by decide),constant a (by decide)⟩

lemma all (a:Triple f A B C₀) : All f:=a.start.all

lemma congr (a:Triple f A B C₀) (e:f=ᶠ[atTop] g):Triple g A B C₀:=
  ⟨a.start.congr e,(row_congr a.all e 1).symm.trans a.next,(row_congr a.all e 2).symm.trans a.last⟩

lemma add (a:Triple f A B C₀) (b:Triple g E F P):
    Triple (fun s=>f s+g s) (A+E) (B+F) (C₀+P):=
  ⟨a.start.add b.start,by rw [row_add a.all b.all,a.next,b.next],by rw [row_add a.all b.all,a.last,b.last]⟩

lemma sub (a:Triple f A B C₀) (b:Triple g E F P):
    Triple (fun s=>f s-g s) (A-E) (B-F) (C₀-P):=
  ⟨a.start.sub b.start,by rw [row_sub a.all b.all,a.next,b.next],by rw [row_sub a.all b.all,a.last,b.last]⟩

lemma mul (a:Triple f A B C₀) (b:Triple g E F P):
    Triple (fun s=>f s*g s) (A*E) (A*F+B*E) (A*P+B*F+C₀*E):=by
  refine ⟨a.start.mul b.start,?_,?_⟩
  · rw [row₁ a.all b.all,a.next,b.next,row_base a.start,row_base b.start]
  rw [row₂ a.all b.all,a.next,b.next,a.last,b.last,row_base a.start,row_base b.start]

lemma times (a:Triple f A B C₀) (x:ℝ):
    Triple (fun s=>x*f s) (pc x*A) (pc x*B) (pc x*C₀):=by
  simpa only [zero_mul,add_zero] using (const x).mul a

lemma slide (a:Triple f A B C₀):
    Triple (fun s=>f s/s) 0 A B:=
  ⟨Read.shift a.all,(bump a.all 0).trans (row_base a.start),(bump a.all 1).trans a.next⟩

end Triple

end Moor
