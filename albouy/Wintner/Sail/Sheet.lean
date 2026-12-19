module

public import Sail.Predict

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

/-- The full operator on an arbitrary finite label set, before restricting
to a 4-label minor. It acts only on differences. -/
def sheet {R : Type} [CommRing R] (D : ι → ι → R) (X : ι → R) (i : ι) :=
  ∑ j,D i j*(X j-X i)

lemma sheet_shift {R : Type} [CommRing R] (D : ι → ι → R) {X Y : ι → R}
    (e : ∀ i j,X i-X j=Y i-Y j) : sheet D X=sheet D Y := by
  funext i
  simp only [sheet,e]

lemma sheet_scale {R : Type} [CommRing R] (D : ι → ι → R) (X : ι → R) (r s : R) :
    sheet (r • D) (s • X)=(r*s) • sheet D X := by
  funext i
  simp only [sheet,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact Finset.sum_congr rfl fun j _=>by ring

lemma sheet_sum {R : Type} [CommRing R] (D : ι → ι → R) (X Y : ι → R) (r s : R) :
    sheet D (r • X+s • Y)=r • sheet D X+s • sheet D Y := by
  funext i
  simp only [sheet,Pi.smul_apply,smul_eq_mul,Pi.add_apply,mul_sum,←sum_add_distrib]
  exact Finset.sum_congr rfl fun j _=>by ring

lemma sheet_head {D : ι → ι → ps} {d : ℝ → ι → ι → ℝ} {X : ι → ps} {f : ℝ → ι → ℝ}
    (a : ∀ i j,Head (fun t=>d t i j) (D i j)) (w : ∀ i,Head (fun t=>f t i) (X i))
    (i : ι) : Head (fun t=>sheet (d t) (f t) i) (sheet D X i) :=
  head_sum Finset.univ (f:=fun t j=>d t i j*(f t j-f t i)) (p:=fun j=>D i j*(X j-X i))
    (fun j _=>(a i j).mul ((w j).sub (w i)))

lemma sheet_grav (m : ι → ℝ) (q : Row ι ℝ) (x : V ℝ) :
    sheet (grav m q) (angle q x)=angle (force m q) x := by
  funext i
  simp only [angle,sheet,force,grav,sum_dotProduct,smul_dotProduct,smul_eq_mul,sub_dotProduct]

def change (m : ι → ℝ) (q v : Row ι ℝ) (x : V ℝ) :=
  sheet (rate m q v) (angle q x)+sheet (grav m q) (angle v x)

lemma change_d {t : ℝ} (run : Four.Physical m I q v) (e : t∈I) (x : V ℝ) (i : ι) :
    HasDerivAt (fun s => angle (force m (q s)) x i) (change m (q t) (v t) x i) t := by
  simp only [←sheet_grav,change,Pi.add_apply,sheet,←sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro j _
  have w k := Four.dot_deriv (hasDerivAt_pi.mp (run.first _ e) k) x
  exact (gravity_d run e i j).mul ((w j).sub (w i))

lemma change_row {t : ℝ} (run : Four.Physical m I q v) (e : t∈I) (x : V ℝ) (σ : Label → ι) :
    HasDerivAt (fun s => row (force m (q s) ∘ σ) x) (cut σ (change m (q t) (v t) x)) t := by
  simp only [slice]
  exact hasDerivAt_pi.mpr fun i=>(change_d run e x (σ i.succ)).fun_sub (change_d run e x (σ 0))

end Sail
