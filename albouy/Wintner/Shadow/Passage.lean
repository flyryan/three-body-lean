module

public import Shadow.Surge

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

lemma respect {f g u v : ℝ→ℝ} {a : dp} (b : Twin f g a)
    (p : ∀ᶠ t in atTop,f t=u t) (q : ∀ᶠ t in atTop,g t=v t) : Twin u v a := by
  refine ⟨b.left.congr p,b.right.congr q,b.variation.congr ?_⟩
  filter_upwards [p,q] with t l r
  rw [l,r]

def JointColumn (f g : ℝ→ι→ℝ) (a : ι→dp) :=
  ∀ i,Twin (fun t=>f t i) (fun t=>g t i) (a i)

variable {f g f' g' : ℝ→ι→ℝ} {A B : ι→dp} {F G : ℝ→ι→ι→ℝ} {D : ι→ι→dp}

omit [Fintype ι] in
lemma JointColumn.sum (a : JointColumn f g A) (b : JointColumn f' g' B) :
    JointColumn (fun t=>f t+f' t) (fun t=>g t+g' t) (A+B) :=
  fun i=>(a i).add (b i)

omit [Fintype ι] in
lemma JointColumn.projection (a : JointColumn f g A) (σ : Label→ι) :
    PairV (fun t=>cut σ (f t)) (fun t=>cut σ (g t)) (cut σ A) :=
  fun i=>(a (σ i.succ)).sub (a (σ 0))

lemma JointColumn.action (a : JointColumn f g A) (k : Joint F G D) :
    JointColumn (fun t=>sheet (F t) (f t)) (fun t=>sheet (G t) (g t)) (sheet D A) :=
  fun i=>Twin.sum univ (f:=fun t j=> F t i j * (f t j-f t i))
    (g:=fun t j=> G t i j * (g t j-g t i)) (s:=fun j=>D i j * (A j-A i))
    fun j _=>(k i j).mul ((a j).sub (a i))

omit [Fintype ι] in
lemma JointColumn.rewrite (a : JointColumn f g A)
    (p : ∀ᶠ t in atTop, f t=f' t) (q : ∀ᶠ t in atTop,g t=g' t) : JointColumn f' g' A :=
  fun i=>respect (a i) (p.mono fun _ l=>congrFun l i) (q.mono fun _ l=>congrFun l i)

def duoCol (a b : ι→ps) := fun i => dual (a i) (b i)

omit [Fintype ι] in
lemma clip (σ : Label→ι) (a b : ι→ps) :
    cut σ (duoCol a b)=couple (cut σ a) (cut σ b) := by
  funext i
  apply TrivSqZeroExt.ext <;> simp [couple,duoCol,Beam.cut]

omit [Fintype ι] in
lemma clip_zero (σ : Label→ι) {R : Type} [AddGroup R] : cut σ (0:ι→R)=0 := by
  ext i
  simp [Beam.cut]

end Shadow
