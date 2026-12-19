module

public import Shadow.Powers

@[expose] public section
noncomputable section
namespace Shadow
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

open Ridge
variable {A B : ι→ι→ℝ} {g : Profile} {D E : ι→ι→ps} {l : Profile → ps}

variable {W' : Row ι ℝ} {F : ι→ℝ}
local notation "Y₀" => angle u y
local notation "X₀" => angle u x
local notation "Z₀" => offset m u x k

def product (Z F : ι→ℝ) (i j : ι) := (Z j-Z i)*(F j-F i)

def gradient (m : ι→ℝ) (u : Row ι ℝ) (Z F Y : ι→ℝ) (g : Profile) :=
  basket m u (product Z F) g Y

omit [Fintype ι] in
lemma relative (w : ∀ i,W' i=F i • x) (U : Row ι ℝ) (i j : ι) :
    pivot U W' i j=(angle U x j-angle U x i)*(F j-F i) := by
  simp only [pivot,pairs,w,←sub_smul,dotProduct_smul,sub_dotProduct,smul_eq_mul,angle]
  ring

lemma read (w : ∀ i,W' i=F i • x) (U : Row ι ℝ)
    (t : ∀ i j,tag m u i j=g → angle U x j-angle U x i=s*(Z j-Z i)) :
    basket m u (pivot U W') g Y=s • gradient m u Z F Y g := by
  funext i
  unfold gradient basket
  rw [Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases e : tag m u i j=g
  · rw [ite_eq_left e,ite_eq_left e,relative w,t i j e,product]
    ring
  rw [ite_eq_right e,ite_eq_right e,mul_zero]

lemma size_form (w : ∀ i,W' i=F i • x) (U : Row ι ℝ)
    (t : ∀ i j,tag m u i j=g → angle U x j-angle U x i=s*(Z j-Z i))
    (σ : Label→ι) (X : ι→ℝ) :
    size σ m u (pivot U W') X Y g =
    s * tri (cut σ (gradient m u Z F Y g)) (cut σ X) (cut σ Y) := by
  rw [size,read w U t,cut_scale,tri_mul₁]

variable (p : Crown.Frame m u b x y z k)
include p

lemma borders (h : Apart u) (c : mixed g) :
    let t := spine k g/width k g
    (∀ i j,tag m u i j=g → X₀ j-X₀ i=t*(Z₀ j-Z₀ i)) ∧
    (∀ i j,tag m u i j=g → angle (force m u) x j-angle (force m u) x i =
      (1+k*t)*(Z₀ j-Z₀ i)) := by
  intro t
  have a (i j) (e : tag m u i j=g) : X₀ j-X₀ i=t*(Z₀ j-Z₀ i) := by
    subst g
    exact p.mark h c
  refine ⟨a,fun i j e=>?_⟩
  have l := a i j e
  rw [add_mul,one_mul,mul_assoc,←l]
  unfold offset layer
  ring

end Shadow
