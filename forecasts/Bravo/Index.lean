module

public import Bravo.Confinement

@[expose] public section
noncomputable section
namespace Bravo
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Ephem
open Newton.Pythagoras
open Search (realize point)
open Flyout (left right left_pos right_pos)
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
variable {b₀ δ ε θ θ₀ :ℝ} {i j₀:ℕ}
def goal (i:ℕ):ℝ:= -0.231326+(i+1:ℝ)*π
def sign (i:ℕ) : ℝ:=(-1)^(i+1)
def estimate (i:ℕ):ℝ:=67+(goal i-0.22884)*10000/7921
def offset (i:ℕ) (t:ℝ):ℝ:=0.7921*(t-67)-(goal i-0.22884)
def cost (t:ℝ) := 0.0066*(t-67)+0.024
def boundary (i:ℕ):ℝ:=
  if i=0 then 67 else if i=33 then 200 else estimate i-π*5000/7921

@[simp] lemma goal_even (i:ℕ) : goal (2*i)=mark i+π:=by
  unfold goal mark
  push_cast
  ring

@[simp] lemma goal_odd (i:ℕ) : goal (2*i+1)=mark (i+1):=by
  unfold goal mark
  push_cast
  ring

@[simp] lemma sign_even (i:ℕ) : sign (2*i)= -1:=by
  rw [sign,pow_succ,pow_mul];norm_num

@[simp] lemma sign_odd (i:ℕ) : sign (2*i+1)=1:=by
  rw [sign,pow_succ,←sign,sign_even]
  norm_num

@[simp] lemma first : boundary 0=67:=by norm_num [boundary]
@[simp] lemma last : boundary 33=200:=by norm_num [boundary]

lemma start (hi:i<33) : offset i (boundary i)≤ -1.57 ∧
    (-3.045:ℝ)≤offset i (boundary i)-cost (boundary i):=by
  by_cases a:i=0
  · subst i
    rw [first]
    unfold offset cost goal
    push_cast
    constructor <;> linarith only [pi_gt_d20,pi_lt_d20]
  have h: offset i (boundary i)= -π/2:=by
    rw [boundary,ite_eq_right a,ite_eq_right hi.ne]
    unfold offset estimate
    ring
  have k : boundary i ≤ 200:=by
    rw [boundary,ite_eq_right a,ite_eq_right hi.ne]
    unfold estimate goal
    have h₁:(i:ℝ)≤32:=by exact_mod_cast (by omega :i≤32)
    linarith only [pi_lt_d20,mul_le_mul_of_nonneg_right h₁ pi_pos.le]
  rw [h]
  unfold cost
  constructor <;> linarith only [pi_gt_d20,pi_lt_d20,k]

lemma finish (hi:i<33) : 1.57 ≤ offset i (boundary (i+1)) ∧
    offset i (boundary (i+1))+cost (boundary (i+1))≤3.045:=by
  by_cases a:i+1=33
  · have v:i=32:=by omega
    subst i
    rw [last]
    unfold offset cost goal
    push_cast
    constructor <;> linarith only [pi_gt_d20,pi_lt_d20]
  have h: offset i (boundary (i+1))=π/2:=by
    rw [boundary,ite_eq_right (Nat.succ_ne_zero _),ite_eq_right a]
    unfold offset estimate goal
    push_cast
    ring
  obtain ⟨_,k⟩:=start (i:=i+1) (by omega)
  have x : offset (i+1) (boundary (i+1))= -π/2:=by
    rw [boundary,ite_eq_right (Nat.succ_ne_zero _),ite_eq_right a]
    unfold offset estimate
    ring
  rw [x] at k
  rw [h]
  constructor <;> linarith only [pi_gt_d20,k]

lemma increasing : StrictMonoOn boundary (Iic 33):=by
  intro i _ j hj h
  change j≤33 at hj
  induction j with
  | zero=>omega
  | succ j ih=>
    have a: boundary j<boundary (j+1):=by
      have b:=(start (i:=j) (by omega)).1
      have c:=(finish (i:=j) (by omega)).1
      unfold offset at b c
      linarith only [b,c]
    rcases (Nat.le_of_lt_succ h).eq_or_lt with e|e
    · rwa [e]
    exact (ih (by omega) (by omega)).trans a

lemma mono (hij:i≤j₀) (hj:j₀≤33): boundary i ≤ boundary j₀ :=
  increasing.monotoneOn (hij.trans hj) hj hij

lemma duration (hi:i<33) : Icc (boundary i) (boundary (i+1))⊆Icc (67:ℝ) 200:= by
  refine Icc_subset_Icc ?_ ?_
  · simpa using mono (Nat.zero_le i) hi.le
  simpa using mono (show i+1≤33 by omega) le_rfl

lemma safe (hi:i<33) (ht:t∈Icc (boundary i) (boundary (i+1))) :
    -3.045≤offset i t-cost t ∧ offset i t+cost t≤3.045:=by
  have a:=(start hi).2
  have b:=(finish hi).2
  unfold offset cost at a b ⊢
  constructor <;> linarith only [a,b,ht.1,ht.2]

end Bravo
