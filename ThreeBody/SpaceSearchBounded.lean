module

public import ThreeBody.SpaceSearchFast

/-! # Finite runs agree with the terminating routine exactly when they have enough levels -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}

variable {m : Weights} {j d : ℕ} {p : Packet}

/-- Stop after at most d+1 levels, for use without a prior range witness. -/
def firstUpTo (o : Oracle) (ε : ℚ) : ℕ → Option ℕ
  | 0 => if check o ε (stage o ε 0) then some 0 else none
  | i+1 => match firstUpTo o ε i with
    | some k => some k
    | none => if check o ε (stage o ε (i+1)) then some (i+1) else none

def forecastUpTo (o : Oracle) (m : Weights) (ε : ℚ) (d : ℕ) : Option Packet :=
  (firstUpTo o ε d).map (fun i => issue o m (stage o ε i))

lemma firstUpTo_ok (hj : firstUpTo o ε d = some j) :
    j ≤ d ∧ check o ε (stage o ε j) = true := by
  induction d with
  | zero =>
    rw [firstUpTo] at hj
    split at hj
    next h =>
      have : 0 = j := Option.some.inj hj
      exact this ▸ (show 0 ≤ (0:ℕ) ∧ check o ε (stage o ε 0) = true from ⟨le_rfl,h⟩)
    contradiction
  | succ d ih =>
    rw [firstUpTo] at hj
    cases hh : firstUpTo o ε d with
    | none =>
      simp only [hh] at hj
      split at hj
      next h =>
        have : d+1 = j := Option.some.inj hj
        subst j
        exact ⟨le_rfl,h⟩
      contradiction
    | some k =>
      have hk : k = j := by simpa [hh] using hj
      subst k
      exact ⟨(ih hh).1.trans (Nat.le_succ d),(ih hh).2⟩

lemma firstUpTo_eq (h : Hit o ε) (hd : firstStage o ε h ≤ d) :
    firstUpTo o ε d = some (firstStage o ε h) := by
  induction d with
  | zero =>
    have he : firstStage o ε h = 0 := by omega
    have hh := first_ok h
    rw [he] at hh
    simp [he,firstUpTo,hh]
  | succ d ih =>
    by_cases hl : firstStage o ε h ≤ d
    · simp [firstUpTo,ih hl]
    have he : firstStage o ε h = d+1 := by omega
    have hn : firstUpTo o ε d = none := by
      cases hh : firstUpTo o ε d with
      | none => rfl
      | some j =>
        obtain ⟨hj,hj'⟩ := firstUpTo_ok hh
        exact False.elim (hl ((first_le h hj').trans hj))
    have hh := first_ok h
    rw [he] at hh
    simp [he,firstUpTo,hn,hh]

theorem forecastUpTo_eq (h : Hit o ε) (hd : firstStage o ε h ≤ d) :
    forecastUpTo o m ε d = some (fast o m ε h) := by
  simp [forecastUpTo,firstUpTo_eq h hd,fast]

theorem forecastUpTo_iff :
    forecastUpTo o m ε d = some p ↔
    ∃ h : Hit o ε, firstStage o ε h ≤ d ∧ fast o m ε h = p := by
  constructor
  · intro h
    have h₁ : ∃ j, firstUpTo o ε d = some j := by
      unfold forecastUpTo at h
      cases e : firstUpTo o ε d with
      | none => simp [e] at h
      | some j => exact ⟨j,rfl⟩
    obtain ⟨j,hj⟩ := h₁
    obtain ⟨hle,hpass⟩ := firstUpTo_ok hj
    have hit : Hit o ε := ⟨j,hpass⟩
    have hd := (first_le hit hpass).trans hle
    exact ⟨hit,hd,Option.some.inj ((forecastUpTo_eq hit hd).symm.trans h)⟩
  rintro ⟨h,hd,rfl⟩
  exact forecastUpTo_eq h hd

theorem forecastUpTo_eventually (m : Weights) (H : Accurate o a T) (D : DiskData v a)
    (hε : 0 < ε) (hr : ∃ u, |u| < 1 ∧ stamp (v u) = T) :
    ∀ᶠ d in atTop, forecastUpTo o m ε d = some (forecast o m ε H D hε hr) := by
  have h := (hit_iff H D hε).mpr hr
  filter_upwards [eventually_ge_atTop (firstStage o ε h)] with d hd using forecastUpTo_eq h hd

end Search

end ThreeBody.Space
