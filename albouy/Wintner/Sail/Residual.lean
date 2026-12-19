module

public import Sail.Mask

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

def err (L : Grid ι) (X : ι → ps) (i : ι) :=
  (X i-X L.o)-(X L.a-X L.o)*pc (L.p i)-(X L.c-X L.o)*pc (L.r i)

omit [Fintype ι] in
lemma err_head {A : ι → ps} {f : ℝ → ι → ℝ} (L : Grid ι)
    (h : ∀ i,Head (fun t=>f t i) (A i)) (i : ι) :
    Head (fun t=>L.err (f t) i) (err L A i) :=
  (((h i).sub (h L.o)).sub (((h L.a).sub (h L.o)).mul (head_const _))).sub
    (((h L.c).sub (h L.o)).mul (head_const _))

omit [Fintype ι] in
lemma err_scale (L : Grid ι) (X : ι → ℝ) (k : ℝ) (i : ι) :
    L.err (k • X) i=k*L.err X i := by
  simp only [Grid.err,Pi.smul_apply,smul_eq_mul]
  ring

lemma err_sheet {X : ι → ℝ}
    (e : ∀ g∈bins m u,L.Holds (rows m u g X)) (l : Profile → ps) (i : ι) :
    err L (sheet (gather m u l) (col X)) i=0 := by
  simp only [err,recover_sheet,←sum_sub_distrib,Finset.sum_mul]
  refine sum_eq_zero fun g hg=>?_
  have w := congrArg pc (e g hg i)
  simp only [Grid.err,map_mul,map_sub,map_zero] at w
  linear_combination l g*w

namespace Pitch
variable (p : Pitch m u L x y z a b₁ c d)
include p

lemma entire (f : resolves m u L x) (g : resolves m u L y)
    (w : L.Holds Z) : ∀ k∈bins m u,L.Holds (rows m u k Z) := by
  obtain ⟨r,s,p'⟩ := p.hX.join p.hY w p.base
  intro k v
  by_cases n : mixed k
  · apply (f k v n).both (g k v n) (p:=r) (r:=s)
    intro i j
    simp only [rows,actOn_linear p']
    ring
  exact p.rest n f g p'

lemma vanish_err (f : resolves m u L x) (g : resolves m u L y) (h : L.Holds Z) (i : ι) :
    err L (sheet (predicted m u) (col Z)) i=0 :=
  err_sheet (p.entire f g h) (fun k=>invr k^3) i

lemma leading (f : resolves m u L x) (g : resolves m u L y)
    (v : V ℝ) (h : L.Holds (angle u v)) (k : L.Holds (angle (force m u) v)) (i : ι) :
    err L (sheet (predicted m u) (shifted m u v)) i=0 := by
  have a := p.vanish_err f g h i
  have b := p.vanish_err f g k i
  rw [shifted,sub_eq_add_neg,←neg_smul,←one_smul ps (col (angle u v)),sheet_sum]
  simp only [err,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] at *
  linear_combination a-px*b

end Pitch

end Sail
