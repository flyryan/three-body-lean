module

public import Shadow.Mean
public import Shadow.Response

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

def twist (x y z : ℝ) := (Real.sqrt (x^2+y^2))⁻¹^5*y*z

def load (m F : ι→ℝ) := fun i=>m i*F i

open Crown

omit [Fintype ι] in
lemma supported {τ : Equiv.Perm ι} (t : ∀ i,Crown.Twin X Y Z m i (τ i))
    (odd : ∀ i,F (τ i)= -F i) (i : ι) (w : load m F i=0) :
    matched X Y Z (load m F) i := by
  refine ⟨τ i,(t i).toOpp,?_⟩
  change m (τ i)*F (τ i)=m i*F i
  rw [(t i).eq,odd,mul_neg]
  change m i*F i=0 at w
  rw [w,neg_zero]

omit [Fintype ι] in
lemma gone {τ : Equiv.Perm ι} (q : Chart X Y Z)
    (t : ∀ i,Crown.Twin X Y Z m i (τ i)) (h : ∀ i,0<m i)
    (odd : ∀ i,F (τ i)= -F i) (r : Crown.Twin X Y Z (load m F) i j) :
    F i=0 ∧ F j=0 := by
  have l := Crown.same q r.toOpp (t i).toOpp
  subst j
  have w := r.eq
  unfold load at w
  rw [(t i).eq,odd] at w
  have g := mul_left_cancel₀ (h i).ne' w
  rw [odd]
  constructor <;> linarith

variable (p : Crown.Frame m u b x y z k)
include p

lemma read_gradient (h : Apart u) (e : Hit X₀ (tall m u y) Z₀ r s i j)
    (b₀ : ι) (d : F b₀=0) :
    Crown.shell X₀ (tall m u y) Z₀ (load m F) twist r s b₀=
      gradient m u Z₀ F Y₀ (tag m u i j) b₀ := by
  unfold Crown.shell gradient basket
  apply sum_congr rfl
  intro l _
  unfold Crown.atom
  have eq : tag m u b₀ l=tag m u i j ↔ Hit X₀ (tall m u y) Z₀ r s b₀ l :=
    Crown.correspond p.toOriented h e
  by_cases z' : Hit X₀ (tall m u y) Z₀ r s b₀ l
  · have n : b₀≠l := fun v=>z'.height (congrArg _ v)
    rw [ite_eq_left z',ite_eq_left (eq.mpr z'),twist,Crown.square p.toOriented h b₀ l n]
    unfold tall bias product load pairs
    rw [diff,d,sub_zero]
    ring
  rw [ite_eq_right z',ite_eq_right (mt eq.mp z'),mul_zero]

end Shadow
