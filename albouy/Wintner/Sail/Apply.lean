module

public import Sail.Sheet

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

def col (X : ι → ℝ) := fun i => pc (X i)
def shifted (m : ι → ℝ) (u : Row ι ℝ) (x : V ℝ) :=
  col (angle u x)-px • col (angle (force m u) x)

omit [Fintype ι] in
lemma cut_head {X : ι → ps} {f : ℝ → ι → ℝ}
    (σ : Label → ι) (e : ∀ i,Head (fun t => f t i) (X i)) :
    Leads (fun t => cut σ (f t)) (cut σ X) := fun i=>(e (σ i.succ)).sub (e (σ 0))

omit [Fintype ι] in
lemma cut_scale {R : Type} [CommRing R] (σ : Label → ι) (X : ι → R) (a : R) :
    cut σ (a • X)=a • cut σ X := by
  funext k
  simp only [Beam.cut,Pi.smul_apply,smul_eq_mul,mul_sub]

omit [Fintype ι] in
lemma cut_sum {R : Type} [CommRing R] (σ : Label → ι) (X Y : ι → R) :
    cut σ (X+Y)=cut σ X+cut σ Y := by
  funext k
  simp only [Beam.cut,Pi.add_apply]
  ring

omit [Fintype ι] in
lemma cut_col (σ : Label → ι) (X : ι → ℝ) : cut σ (col X)=constV (cut σ X) := by
  funext k
  simp only [Beam.cut,col,constV,map_sub]

lemma first_column (s : Separate m I q v u) (x : V ℝ) (i : ι) :
    Head (fun t=>angle (atScale q t) x i) (shifted m u x i) := by
  have a := (vector s i).dot (constant_leads x)
  simpa only [shifted,col,ribbon,angle,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    sub_dotProduct,smul_dotProduct,const_dot] using a

lemma second_column (s : Separate m I q v u) (x : V ℝ) (i : ι) :
    Head (fun t=>angle (v t) x i) (col (angle u x) i) := by
  have k : Leads (fun t=>v t i) (constV (u i)) := s.speed i
  simpa only [col,angle,const_dot] using k.dot (constant_leads x)

lemma along_scale (m : ι → ℝ) (q : ℝ → Row ι ℝ) (x : V ℝ) {t : ℝ} (e : 0<t) :
    sheet (grav m (atScale q t)) (angle (atScale q t) x) =
      t^2 • angle (force m (q t)) x := by
  have v : angle (atScale q t) x=t⁻¹ • angle (q t) x := by
    funext i
    simp only [angle,atScale,Pi.smul_apply,smul_dotProduct,smul_eq_mul]
  rw [grav_scale m q e,v,sheet_scale,show t^3*t⁻¹=t^2 by field_simp,sheet_grav]

lemma along_d (m : ι → ℝ) (q v : ℝ → Row ι ℝ) (x : V ℝ) {t : ℝ} (e : 0<t) :
    sheet (rate m (atScale q t) (v t)) (angle (atScale q t) x)+
      sheet (grav m (atScale q t)) (angle (v t) x) =
      t^3 • change m (q t) (v t) x := by
  have w : angle (atScale q t) x=t⁻¹ • angle (q t) x := by
    funext i
    simp only [angle,atScale,Pi.smul_apply,smul_dotProduct,smul_eq_mul]
  have a := sheet_scale (grav m (q t)) (angle (v t) x) (t^3) 1
  rw [mul_one,one_smul] at a
  rw [grav_scale m q e,w,rate_scale m q v e,sheet_scale,show t^4*t⁻¹=t^3 by field_simp,
    a,change,smul_add]

lemma force_head (s : Separate m I q v u) (x : V ℝ) (i : ι) :
    Head (fun t=>t^2*angle (force m (q t)) x i) (sheet (predicted m u) (shifted m u x) i) := by
  refine (sheet_head (predict s) (first_column s x) i).congr ?_
  filter_upwards [eventually_gt_atTop 0] with t e
  exact congrFun (along_scale m q x e) i

lemma change_head (s : Separate m I q v u) (x : V ℝ) (i : ι) :
    Head (fun t=>t^3*change m (q t) (v t) x i)
      (sheet (inferred m u) (shifted m u x) i+sheet (predicted m u) (col (angle u x)) i) := by
  refine ((sheet_head (infer s) (first_column s x) i).add
    (sheet_head (predict s) (second_column s x) i)).congr ?_
  filter_upwards [eventually_gt_atTop 0] with t e
  exact congrFun (along_d m q v x e) i

end Sail
