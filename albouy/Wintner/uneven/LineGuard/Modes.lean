module

public import LineGuard.Direction

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {n k : ℕ} {s : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
variable {l a w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]
variable {T X Y Z : Vec ℝ} {T' X' Y' Z' : Vec F}

local notation "X₀" => (sites j₂ j₃)
local notation "T₀" => (shape 1 t)
local notation "M₀" => (gravity m X₀)
local notation "H₀" => (pair m X₀)
variable {g : ℝ}
namespace Family
variable (f : Family m j₂ j₃ l a β 1 t p g) (bal : Balanced m j₂ j₃ l)
  (h : GridAt A m (sites j₂ j₃) l)
include f bal h

lemma half {r : F} (e : Red A t r) (ne : β≠0) (ok : knot grid ![0,0,1,r] opH ≠ 0) :
    β=1/2 := by
  have k := h.cubic (Image.shape_at .one e)
  have hn : knot X₀ T₀ H₀ ≠ 0 :=
    Over.nonzero k ((_root_.map_ne_zero (prime (FieldAt A))).mpr ok)
  obtain ⟨b,y,-⟩:=f.low bal
  rw [(mul_eq_zero.mp b).resolve_left ne,mul_zero,zero_div,add_zero] at y
  have j := (mul_eq_zero.mp y).resolve_right hn
  nlinarith [f.sign]

lemma flat {r s : F} (e : Red A t r) (z : β=0)
    (ok : bend grid ![0,0,1,r] opM ≠ 0)
    (good : -4*knot grid ![0,0,1,r] opH/bend grid ![0,0,1,r] opM=s) :
    Red A p s := by
  have d:=Image.shape_at .one e
  have c:=h.quadratic d
  have j:=h.cubic d
  have ne : bend X₀ T₀ M₀≠0 := Over.nonzero c ((_root_.map_ne_zero (prime (FieldAt A))).mpr ok)
  have y:=(f.low bal).2.1
  rw [z] at y
  have hp : p= -4*knot X₀ T₀ H₀/bend X₀ T₀ M₀ := (eq_div_iff ne).mpr (by linear_combination 4*y)
  rw [hp,←good]
  exact (((Red.nat 4).neg.mul j).div c ok)

omit f bal h in
lemma toRed (n : ℕ) (z : Over A t (n*1)) : Red A t n := by
  unfold Red
  rwa [mul_one,←map_natCast (prime (FieldAt A))] at z

set_option maxHeartbeats 900000 in
lemma choices {s : FieldAt A} (y : Over A t s) :
    (β=1/2 ∧ bend X₀ T₀ M₀=0 ∧ (Red A t 14 ∨ Red A t 52)) ∨
    (β=0 ∧ ((Red A t 10 ∧ Red A p 51) ∨ (Red A t 38 ∧ Red A p 26) ∨
      (Red A t 56 ∧ Red A p 40))) := by
  by_cases z : β=0
  · refine .inr ⟨z,?_⟩
    have C := (h.ob_images .one y).eq Over.zero ((f.low bal).2.2 z)
    rcases roots3 C with r|r|r
    · rw [r] at y
      have e : Red A t 10:=toRed 10 y
      left
      exact ⟨e,f.flat bal h e z (by decide +kernel) (by decide +kernel)⟩
    · rw [r] at y
      have e : Red A t 38:=toRed 38 y
      right;left
      exact ⟨e,f.flat bal h e z (by decide +kernel) (by decide +kernel)⟩
    · rw [r] at y
      have e : Red A t 56:=toRed 56 y
      right;right
      exact ⟨e,f.flat bal h e z (by decide +kernel) (by decide +kernel)⟩
  · left
    have d := (mul_eq_zero.mp (f.low bal).1).resolve_left z
    have C := (h.bend_images .one y).eq Over.zero d
    rcases roots2 C with r|r
    · rw [r] at y
      have e : Red A t 14:=toRed 14 y
      exact ⟨f.half bal h e z (by decide +kernel),d,.inl e⟩
    · rw [r] at y
      have e : Red A t 52:=toRed 52 y
      exact ⟨f.half bal h e z (by decide +kernel),d,.inr e⟩
end Family

end LineGuard
