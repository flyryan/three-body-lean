module

public import ThreeBody.SpaceFlyoutCoulombQuick

/-! # An exact energy predicate at the ordinary starting instant -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Enclosures hiding Point point
open Search (Positions Point point realize)
variable {p : Problem} {m : ℕ}

open BoundedPair (Trial Five spare)

lemma five_down {v a p m n e w b R d : ℝ} (h : Five a p m n e w b R d)
    (hp : 0 < p) (hm : 0 < m) (hr : 0 ≤ R) (hv : v ≤ e) :
    Five a p m n v w b R d := by
  have hh : spare a p m e R d ≤ spare a p m v R d := by
    unfold spare
    gcongr
  exact ⟨h.size,h.out,h.fast,h.room.trans_le hh,
    h.surplus.trans_le (pow_le_pow_left₀ h.room.le hh _)⟩

lemma five_up {a p m n e w b R d : ℝ} (h : Five a p m n e w b R d)
    {i : ℕ → ℝ} (hi : Tendsto i atTop (𝓝 e)) :
    ∀ᶠ j in atTop, Five a p m n (i j) w b R d := by
  have hh : Tendsto (fun j => spare a p m (i j) R d) atTop (𝓝 (spare a p m e R d)) := by
    unfold spare
    exact tendsto_const_nhds.sub ((((hi.const_mul 2).mul_const m).mul_const p).mul_const R)
  filter_upwards [hh.eventually (lt_mem_nhds h.room),
    (hh.pow 2).eventually (lt_mem_nhds h.surplus)] with j hj hk
  exact ⟨h.size,h.out,h.fast,hj,hk⟩

def Immediate (p : Problem) (hp : p.Valid) :=
  let A := (p.system hp).physical
  Trial A (A.energyOf (realize p.X) (realize p.V)) (realize p.X) (realize p.V)

lemma quick_implies {b : Bool} (h : quick p n = some b) :
    ∃ hp : p.Valid, Immediate p hp ∧ recurrent p = b := by
  unfold quick at h
  split at h
  next ht =>
    obtain ⟨hp,ht⟩ := ht
    let A := (p.system hp).physical
    refine ⟨hp,?_,Option.some.inj h⟩
    exact five_down ((fiveQ_value hp _).mp ht) (add_pos A.h₂ A.h₃) A.total_pos
      (real_inner_self_nonneg) ((cap_bounds hp).1 n)
  contradiction

theorem quick_eventual (hp : p.Valid) (b : Bool) :
    (∀ᶠ n in atTop, quick p n = some b) ↔ Immediate p hp ∧ recurrent p = b := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h.exists
    exact (quick_implies hn).choose_spec
  rintro ⟨ht,hr⟩
  filter_upwards [five_up ht (cap_bounds hp).2] with n hn
  exact (ite_eq_left (show p.Valid ∧ fiveQ p (capQ p n) = true from
    ⟨hp,(fiveQ_value hp _).mpr hn⟩)).trans (congrArg some hr)

theorem quick_sound {b : Bool} (hh : quick p n = some b) :
    ∃ hp : p.Valid, ∀ D f, p.Flight hp D f → Outcome D f ∧ Indicates f b := by
  obtain ⟨hp,ht,hr⟩ := quick_implies hh
  refine ⟨hp,fun D f H => ?_⟩
  have A : MaximalFlight _ _ _ D f := H
  have hh : Outcome D f := by
    apply (BoundedPair.trial_iff (Ejection.journey A)).mpr
    refine ⟨0,A.flight.origin,?_,?_⟩
    · rw [A.position,←fromTrio_ok]
      exact p.ordinary hp
    rw [A.position,A.velocity.deriv]
    exact ht
  exact ⟨hh,(answer hp H hh b).mp hr⟩

end Tidal.LongRange

end ThreeBody.Space
