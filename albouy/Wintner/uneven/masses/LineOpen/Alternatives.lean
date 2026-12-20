module

public import LineOpen.Pivot

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}
variable {m : Vec ℝ} {x y l a b δ t p g s : ℝ}
local notation "X₀" => (sites x y)
local notation "T₀" => (EqualStep.shape 1 t)
local notation "M₀" => (gravity m X₀)
local notation "H₀" => (pair m X₀)
variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]

namespace Lift
variable (f : Lift W m x y l a b 1 t p g)
  (h : GridAt A m (sites x y) l)
include f h

lemma half {r : F} (e : Red A t r) (ne : b≠0) (ok : knot grid ![0,0,1,r] opH ≠ 0) :
    b=1/2 := by
  have k := h.cubic (Image.shape_at .one e)
  have hn : knot X₀ T₀ H₀ ≠ 0 :=
    Over.nonzero k ((_root_.map_ne_zero (prime (FieldAt A))).mpr ok)
  obtain ⟨b,y,-⟩:=f.low
  rw [(mul_eq_zero.mp b).resolve_left ne,mul_zero,zero_div,add_zero] at y
  have j := (mul_eq_zero.mp y).resolve_right hn
  nlinarith [f.sign]

lemma flat {r s : F} (e : Red A t r) (z : b=0)
    (ok : bend grid ![0,0,1,r] opM ≠ 0)
    (good : -4*knot grid ![0,0,1,r] opH/bend grid ![0,0,1,r] opM=s) :
    Red A p s := by
  have d:=Image.shape_at .one e
  have c:=h.quadratic d
  have j:=h.cubic d
  have ne : bend X₀ T₀ M₀≠0 := Over.nonzero c ((_root_.map_ne_zero (prime (FieldAt A))).mpr ok)
  have y:=(f.low).2.1
  rw [z] at y
  have hp : p= -4*knot X₀ T₀ H₀/bend X₀ T₀ M₀ := (eq_div_iff ne).mpr (by linear_combination 4*y)
  rw [hp,←good]
  exact (((Red.nat 4).neg.mul j).div c ok)

set_option maxHeartbeats 900000 in
lemma choices {s : FieldAt A} (y : Over A t s) :
    (b=1/2 ∧ bend X₀ T₀ M₀=0 ∧ (Red A t 14 ∨ Red A t 52)) ∨
    (b=0 ∧ ((Red A t 10 ∧ Red A p 51) ∨ (Red A t 38 ∧ Red A p 26) ∨
      (Red A t 56 ∧ Red A p 40))) := by
  by_cases z : b=0
  · refine .inr ⟨z,?_⟩
    have C := (h.ob_images .one y).eq Over.zero ((f.low).2.2 z)
    rcases roots3 C with r|r|r
    · rw [r] at y
      have e : Red A t 10:=LineGuard.Family.toRed 10 y
      left
      exact ⟨e,f.flat h e z (by decide +kernel) (by decide +kernel)⟩
    · rw [r] at y
      have e : Red A t 38:=LineGuard.Family.toRed 38 y
      right;left
      exact ⟨e,f.flat h e z (by decide +kernel) (by decide +kernel)⟩
    · rw [r] at y
      have e : Red A t 56:=LineGuard.Family.toRed 56 y
      right;right
      exact ⟨e,f.flat h e z (by decide +kernel) (by decide +kernel)⟩
  · left
    have d := (mul_eq_zero.mp (f.low).1).resolve_left z
    have C := (h.bend_images .one y).eq Over.zero d
    rcases roots2 C with r|r
    · rw [r] at y
      have e : Red A t 14:=LineGuard.Family.toRed 14 y
      exact ⟨f.half h e z (by decide +kernel),d,.inl e⟩
    · rw [r] at y
      have e : Red A t 52:=LineGuard.Family.toRed 52 y
      exact ⟨f.half h e z (by decide +kernel),d,.inr e⟩

end Lift

end LineOpen
