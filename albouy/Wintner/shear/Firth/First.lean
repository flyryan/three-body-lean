module

public import Firth.Echo

@[expose] public section
noncomputable section
namespace Firth
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset Strait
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
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

variable {U W : ℝ → ps} {f₃ : ℝ → ℝ} {n : ℕ}

lemma echo_const (a : ℝ) : Echo (fun _ => a) (fun _ => pc a) := by
  intro n
  let p : Deck := fun i => if i=0 then C a else 0
  refine ⟨p,⟨fun i _ => ?_,?_⟩,fun i _ z => ?_⟩
  · unfold p;split <;> simp
  · have q (t : ℝ) : Horizon.cut p n t = a := by
      rw [Horizon.cut,Finset.sum_eq_single_of_mem 0 (by simp)]
      · simp [p]
      · intro i _ e
        simp [p,e]
    simp [Tiny,q]
  · simp only [p,PowerSeries.coeff_C]
    split <;> simp_all

lemma Echo.shift (h : Echo f₁ U) : Echo (fun t => f₁ t / t) (fun z => px*U z) := by
  intro n
  obtain ⟨p,a,r⟩ := h n
  refine ⟨_,a.shift.down (Nat.le_succ _),fun i l z => ?_⟩
  cases i with
  | zero => simp [shiftOp]
  | succ i => simpa [shiftOp,PowerSeries.coeff_succ_X_mul] using r i (by omega) z

lemma Echo.init (h : Echo f₁ U) (l : Tendsto f₁ atTop (𝓝 r)) (z : ℝ) :
    atₚ 0 (U z) = r := by
  obtain ⟨p,a,b⟩ := h 0
  rw [←b 0 le_rfl,a.origin l,eval_C]

omit [Fintype ι] in
lemma echo_sum (l : Finset ι) {f : ι → ℝ → ℝ} {U : ι → ℝ → ps}
    (h : ∀ i∈l, Echo (f i) (U i)) :
    Echo (fun t => ∑ i∈l, f i t) (fun z => ∑ i∈l, U i z) := by
  induction l using Finset.induction with
  | empty => simpa using echo_const 0
  | @insert a l e ih =>
    simp only [sum_insert e]
    exact (h a (by simp)).add (ih fun i hi => h i (mem_insert_of_mem hi))

def Gain (n : ℕ) (f : ℝ→ℝ) (c : ℝ) := Tendsto (fun t => t^n*f t) atTop (𝓝 c)

theorem Echo.gain (h : Echo f₁ U) :
    Gain n f₁ r ↔ (∀ i<n, ∀ z, atₚ i (U z)=0) ∧ ∀ z, atₚ n (U z)=r := by
  obtain ⟨p,b,d⟩ := h n
  let q : Deck := fun i => if i=n then C r else 0
  have z (t : ℝ) : Horizon.cut q n t = r / t^n := by
    rw [Horizon.cut,sum_eq_single_of_mem n (by simp)]
    · simp [q]
    · intro i _ e; simp [q,e]
  constructor
  · intro l
    have v : Fits f₁ q n := by
      refine ⟨fun i _ => by unfold q; split <;> simp,?_⟩
      have k := (show Tendsto _ _ _ from l).sub_const r
      rw [sub_self] at k
      refine k.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [z];field_simp
    constructor
    · intro i l x
      rw [←d _ l.le,b.unique v i l.le]
      simp [q,l.ne]
    · intro x
      rw [←d _ le_rfl,b.unique v n le_rfl]
      simp [q]
  · rintro ⟨k,l⟩
    have eq (t : ℝ) : Horizon.cut p n t = Horizon.cut q n t := by
      apply sum_congr rfl
      intro i hi
      rcases (Nat.le_of_lt_succ (mem_range.mp hi)).eq_or_lt with e|e
      · subst i; simp [d _ le_rfl,l,q]
      simp [d _ e.le,k i e,e.ne,q]
    have r₁ := (show Tendsto _ _ _ from b.rem).add_const r
    rw [zero_add] at r₁
    refine r₁.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [eq,z];field_simp;ring

end Firth
