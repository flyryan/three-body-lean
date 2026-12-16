module

public import ThreeBody.SpatialEveryThreshold

/-! # Detecting each leading term through a specified order -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
variable {q : ℝ → ℝ} {α β γ δ ε : ℝ} {A₁ A₂ : Imprint} {r₁ r₂ v₁ v₂ : ℝ}

namespace Compare

lemma weighed (h : Tendsto q (𝓝[≠] 0) (𝓝 b)) (hb : b≠0) :
    Lead n (fun u => p u*q u) 0 ↔ Lead n p 0 := by
  constructor
  · intro hp
    have ht := hp.divided h hb
    rw [zero_div] at ht
    exact ht.congr ((h.eventually_ne hb).mono fun u hu => mul_div_cancel_right₀ (p u) hu)
  intro hp
  simpa only [zero_mul] using hp.weight h

lemma split_term {m r : ℕ} (a : ℝ) (hp : Tendsto p (𝓝[≠] 0) (𝓝 b)) (hb : b≠0)
    (hq : Lead m q c) (h : r<m) :
    Lead n (fun u => a*u^r*p u+q u) 0 ↔ (r≤n → a=0) ∧ Lead n q 0 := by
  rcases le_or_gt r n with hr|hr
  · constructor
    · intro ht
      have he := (combine (shift_term r a hp) hq h).unique (ht.zero hr)
      have hz := (mul_eq_zero.mp he).resolve_right hb
      exact ⟨fun _ => hz,by simpa only [hz,zero_mul,zero_add] using ht⟩
    rintro ⟨ha,hq'⟩
    simpa only [ha hr,zero_mul,zero_add] using hq'
  have ht := combine (shift_term r a hp) hq h
  exact ⟨fun _ => ⟨fun hi => (hr.not_ge hi).elim,hq.lower (hr.trans h)⟩,
    fun _ => ht.lower hr⟩

lemma last_term (hn : n≤9) (h : Lead 9 p a) : Lead n p 0 ↔ (9≤n → a=0) := by
  rcases hn.eq_or_lt with rfl|hu
  · exact ⟨fun k _ => h.unique k,fun ha => ha le_rfl ▸ h⟩
  exact ⟨fun _ hl => (hu.not_ge hl).elim,fun _ => h.lower hu⟩

end Compare

end ThreeBody.Space.Tidal.LongRange.Impact
