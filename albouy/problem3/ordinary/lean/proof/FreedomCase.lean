import FreedomSingle

/-! The middle case. Some scalar velocity is algebraically free.
Any such coordinate suffices for a generically finite list. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction
variable {S : Set Snapshot} {m : Data} {h : ℝ} {ℓ : V ℝ}

def oneFreeRate (S : Set Snapshot) : Prop :=
  (∃ i, ¬rateEquation S i) ∧ ∀ i, ¬rateEquation S i → finiteAfter S i

theorem middle_case (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (k : (cartEquations S).height=(positionEquations S).height+5) :
    oneFreeRate S := by
  have v := Ideal.height_ne_top (Tilt.pos_prime s p).ne_top
  constructor
  · by_contra! g
    have j := (rates_iff p).mpr g
    have w := (ENat.add_le_add_iff_left v).mp (j.ge.trans k.le)
    norm_num at w
  exact fun _ z => one_rate_suffices s p k.ge z

theorem middle_position (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+5) :
    1≤(positionEquations S).height := by
  have := Tilt.pos_prime s p
  apply Order.one_le_iff_ne_zero.mpr
  intro e
  rw [e,zero_add] at k
  exact (no_positions.mpr (Ideal.height_eq_zero_iff_eq_bot.mp e))
    (plane_position (fifth_necessary s p k u).2.2)

theorem rate_trichotomy (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0) :
    let d := (positionEquations S).height
    let k := (cartEquations S).height
    (k=d+4 ∧ ((d=0 ∧ cartEquations S=cartEquations (m.shell h ℓ)) ∨
      (d=1 ∧ ℓ=0 ∧ planeRelation S) ∨
      (d=2 ∧ onePlane S ∧ (ℓ≠0 → ∀ r∈S, Frame.inPlane ℓ r)))) ∨
    (k=d+5 ∧ 1≤d ∧ oneFreeRate S) ∨
    (k=d+6 ∧ algebraicRates S ∧ finiteRates S) := by
  dsimp only
  have v := Ideal.height_ne_top (Tilt.pos_prime s p).ne_top
  have a := Freedom.lower s p n
  have b := Freedom.bound p
  rw [show (6:ℕ∞)=4+1+1 by norm_num,←add_assoc,←add_assoc] at b
  rcases Freedom.triple a b (by simp [v]) with t|t|t
  · exact Or.inl (least_above_positions s p u n t.le)
  · rw [add_assoc,show (4:ℕ∞)+1=5 by norm_num] at t
    exact Or.inr (Or.inl ⟨t,middle_position s p u t,middle_case s p t⟩)
  rw [add_assoc,add_assoc,show (4:ℕ∞)+(1+1)=6 by norm_num] at t
  have w := (rates_iff p).mp t
  exact Or.inr (Or.inr ⟨t,w,rates_finite s p w⟩)

end
end Three.RealPhase.Data
