module

public import Strait.Answer
public import Horizon.Shift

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

/-- Evaluate the logarithm in every coefficient at the same real number. -/
def Echo (f : ℝ → ℝ) (A : ℝ → ps) :=
  ∀ n, ∃ p, Fits f p n ∧ ∀ i ≤ n, ∀ z, (p i).eval z = atₚ i (A z)

theorem of_full (h : Full f₁) : ∃ U, Echo f₁ U := by
  choose p hp using h
  refine ⟨fun z => PowerSeries.mk fun i => (p i i).eval z,fun n =>
    ⟨_,hp n,fun i l z => ?_⟩⟩
  rw [PowerSeries.coeff_mk,((hp n).down l).unique (hp i) i le_rfl]

lemma Echo.full (h : Echo f₁ U) : Full f₁ := fun n => by
  obtain ⟨p,h,_⟩ := h n
  exact ⟨p,h⟩

lemma Echo.same (h : Echo f₁ U) (k : Echo f₁ W) : U=W := by
  funext z;ext n
  obtain ⟨p,h,r⟩ := h n
  obtain ⟨q,k,d⟩ := k n
  rw [←r n le_rfl z,←d n le_rfl z,h.unique k n le_rfl]

lemma Echo.congr (h : Echo f₁ U) (k : f₁ =ᶠ[atTop] f₂) : Echo f₂ U := by
  intro n
  obtain ⟨p,a,b⟩ := h n
  refine ⟨p,⟨a.degree,a.rem.congr ?_⟩,b⟩
  filter_upwards [k] with t ht
  simp only [ht]

lemma Echo.add (h : Echo f₁ U) (k : Echo f₂ W) :
    Echo (fun t => f₁ t+f₂ t) (fun z => U z+W z) := by
  intro n
  obtain ⟨p,a,r⟩ := h n
  obtain ⟨q,b,d⟩ := k n
  exact ⟨_,a.plus b,fun i l z => by rw [eval_add,map_add,r i l,d i l]⟩

lemma Echo.sub (h : Echo f₁ U) (k : Echo f₂ W) :
    Echo (fun t => f₁ t-f₂ t) (fun z => U z-W z) := by
  intro n
  obtain ⟨p,a,r⟩ := h n
  obtain ⟨q,b,d⟩ := k n
  exact ⟨_,a.minus b,fun i l z => by rw [eval_sub,map_sub,r i l,d i l]⟩

lemma Echo.mul (h : Echo f₁ U) (k : Echo f₂ W) :
    Echo (fun t => f₁ t*f₂ t) (fun z => U z*W z) := by
  intro n
  obtain ⟨p,a,r⟩ := h n
  obtain ⟨q,b,d⟩ := k n
  refine ⟨_,a.mul b,fun i l z => ?_⟩
  rw [convolution,eval_finsetSum,PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  have e := Finset.mem_antidiagonal.mp hu
  have v : u.1 ≤ n := by omega
  have w : u.2 ≤ n := by omega
  rw [eval_mul,r _ v,d _ w]

end Firth
