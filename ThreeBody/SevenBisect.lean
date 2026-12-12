module

public import ThreeBody.SevenPlan

/-! # Bisection with certified interval signs and an early stop at uncertain sign -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven
namespace Plan

/-- Every query provides a closed interval with a specified maximum
width. This assumption must be justified by the interval calculation. -/
structure Encloses (p : ℝ → ℝ × ℝ) (g : ℝ → ℝ) (a b ε : ℝ) : Prop where
  bounds : ∀ x ∈ Icc a b, (p x).1 ≤ g x ∧ g x ≤ (p x).2
  width : ∀ x ∈ Icc a b, (p x).2 - (p x).1 ≤ ε

def charge (r : ℝ × ℕ) : ℝ × ℕ := (r.1,r.2 + 1)

/-- Return the chosen point and the number of probes, including the
final midpoint. Recurse only when the interval certifies a strict sign. -/
def narrow (p : ℝ → ℝ × ℝ) : ℕ → ℝ → ℝ → ℝ × ℕ
  | 0,l,r => ((l+r)/2,1)
  | n+1,l,r =>
    let z := (l+r)/2
    if (p z).2 < 0 then charge (narrow p n z r)
    else if 0 < (p z).1 then charge (narrow p n l z)
    else (z,1)

variable {p : ℝ → ℝ × ℝ} {d g k : ℝ → ℝ} {a b m u l r ε : ℝ}

/-- Either the retained interval is short enough, or both zero and the
true signed rate belong to the same narrow interval at the chosen point. -/
theorem narrow_bound (h : Bracket d g k a b m) (hp : Encloses p g a b ε)
    (hu : u ∈ Ioo a b) (hz : g u = 0)
    (hl : a ≤ l) (hr : r ≤ b) (hw : u ∈ Icc l r) (n : ℕ) :
    (narrow p n l r).1 ∈ Icc a b ∧ (narrow p n l r).2 ≤ n+1 ∧
    (|(narrow p n l r).1-u| ≤ (r-l)/2^n ∨ |g (narrow p n l r).1| ≤ ε) := by
  induction n generalizing l r with
  | zero =>
    simp only [narrow,pow_zero,div_one]
    refine ⟨⟨?_,?_⟩,le_rfl,Or.inl (abs_le.mpr ⟨?_,?_⟩)⟩ <;>
      linarith only [hl,hr,hw.1,hw.2]
  | succ n ih =>
    let z := (l+r)/2
    have h₁ : l ≤ z := by unfold z; linarith only [hw.1,hw.2]
    have h₂ : z ≤ r := by unfold z; linarith only [hw.1,hw.2]
    have ha : z ∈ Icc a b := ⟨hl.trans h₁,h₂.trans hr⟩
    obtain ⟨h₃,h₄⟩ := hp.bounds z ha
    have hu' := Ioo_subset_Icc_self hu
    rw [narrow]
    by_cases hh : (p z).2 < 0
    · rw [ite_eq_left hh]
      have hc : z ≤ u := by
        by_contra! hn
        linarith only [h.strict hu' ha hn,hz,h₄,hh]
      obtain ⟨hl',hr',hw'⟩ := ih ha.1 hr ⟨hc,hw.2⟩
      have heq : (r-z)/2^n = (r-l)/2^(n+1) := by unfold z; rw [pow_succ]; field_simp; ring
      rw [heq] at hw'
      exact ⟨hl',Nat.succ_le_succ hr',hw'⟩
    rw [ite_eq_right hh]
    by_cases hh' : 0 < (p z).1
    · rw [ite_eq_left hh']
      have hc : u ≤ z := by
        by_contra! hn
        linarith only [h.strict ha hu' hn,hz,h₃,hh']
      obtain ⟨hl',hr',hw'⟩ := ih hl ha.2 ⟨hw.1,hc⟩
      have heq : (z-l)/2^n = (r-l)/2^(n+1) := by unfold z; rw [pow_succ]; field_simp; ring
      rw [heq] at hw'
      exact ⟨hl',Nat.succ_le_succ hr',hw'⟩
    rw [ite_eq_right hh']
    refine ⟨ha,Nat.succ_le_succ (Nat.zero_le _),Or.inr ?_⟩
    change |g z| ≤ ε
    apply abs_le.mpr
    constructor <;> linarith only [h₃,h₄,not_lt.mp hh,not_lt.mp hh',hp.width z ha]

end Plan
end Seven

end ThreeBody
