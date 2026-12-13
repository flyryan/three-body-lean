module

public import ThreeBody.SpaceLocalRead

/-! # Certified physical time comparisons against an inexact query -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

open Horizon.Shared (Point)
variable {C : Config} {a : Jet} {b : Row Jet} {p : Params Cell} {L l h q ε : ℚ}
  {f : ℝ → Phase} {A : Sphere} {T : ℝ}

structure Target where
  mid : ℚ
  err : ℚ
  deriving Repr, DecidableEq

def Target.Covers (u : Target) (T : ℝ) := |T - (u.mid:ℝ)| ≤ (u.err:ℝ)

def Target.exact (q : ℚ) : Target := ⟨q,0⟩

lemma covers_exact (q : ℚ) : (Target.exact q).Covers q := by
  simp [Target.exact,Target.Covers]

variable {u : Target}

def clockValue (C : Config) (b : Row Jet) (u : Target) (q : ℚ) : ℚ :=
  value C q b.2.1 - u.mid * value C q b.2.2

def clockError (C : Config) (b : Row Jet) (u : Target) : ℚ :=
  uncertainty C b.2.1 + |u.mid| * uncertainty C b.2.2 + u.err

def earlier (C : Config) (b : Row Jet) (u : Target) (q : ℚ) :=
  decide (clockValue C b u q + clockError C b u < 0)

def later (C : Config) (b : Row Jet) (u : Target) (q : ℚ) :=
  decide (clockError C b u < clockValue C b u q)

lemma clock_error (hu : u.Covers T) (ha : ‖A‖ ≤ 1)
    (hq : (q:ℝ) ∈ Icc (0:ℝ) 1) (hc : Tracks (Inside C q) (output b) A) :
    |timeResidual T A - (clockValue C b u q:ℝ)| ≤ (clockError C b u:ℝ) := by
  have ht := value_ok hq (show Inside C q b.2.1 A.2.1 from hc (.inr 0))
  have hv := value_ok hq (show Inside C q b.2.2 A.2.2 from hc (.inr 1))
  have hh : |A.2.2| ≤ 1 := (norm_snd_le A.2).trans ((norm_snd_le A).trans ha)
  have hm := mul_le_mul_of_nonneg_left hv (abs_nonneg (u.mid:ℝ))
  have hn := mul_le_mul hu hh (abs_nonneg _) ((abs_nonneg _).trans hu)
  rw [←abs_mul] at hm
  rw [←abs_mul,mul_one] at hn
  simp only [timeResidual,clockValue,clockError,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_abs]
  rw [show A.2.1 - T * A.2.2 - ((value C q b.2.1:ℝ) - (u.mid:ℝ) * (value C q b.2.2:ℝ)) =
    (A.2.1 - value C q b.2.1) - (u.mid:ℝ)*(A.2.2-value C q b.2.2) -
      (T-u.mid)*A.2.2 by ring]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ht hm)) hn)

lemma clock_neg (hu : u.Covers T) (ha : ‖A‖ ≤ 1)
    (hq : (q:ℝ) ∈ Icc (0:ℝ) 1) (hc : Tracks (Inside C q) (output b) A)
    (h : earlier C b u q = true) : timeResidual T A < 0 := by
  have he := (abs_le.mp (clock_error hu ha hq hc)).2
  have hn : (clockValue C b u q:ℝ) + clockError C b u < 0 := by
    exact_mod_cast of_decide_eq_true h
  linarith

lemma clock_pos (hu : u.Covers T) (ha : ‖A‖ ≤ 1)
    (hq : (q:ℝ) ∈ Icc (0:ℝ) 1) (hc : Tracks (Inside C q) (output b) A)
    (h : later C b u q = true) : 0 < timeResidual T A := by
  have he := (abs_le.mp (clock_error hu ha hq hc)).1
  have hn : (clockError C b u:ℝ) < clockValue C b u q := by
    exact_mod_cast of_decide_eq_true h
  linarith

def straddles (C : Config) (b : Row Jet) (u : Target) (l h : ℚ) :=
  (earlier C b u l && later C b u h) || (later C b u l && earlier C b u h)

def Family (C : Config) (b : Row Jet) (v : ℝ → Sphere) :=
  ∀ x ∈ Icc (0:ℝ) 1, Tracks (Inside C x) (output b) (v x)

theorem contains {v : ℝ → Sphere} (hv : Continuous v) (ha : ∀ x, ‖v x‖ ≤ 1)
    (hp : ∀ x, 0 < (v x).2.2) (hb : Family C b v) (hu : u.Covers T)
    (hl : 0 ≤ l) (hh : h ≤ 1) (ho : l ≤ h) (hs : straddles C b u l h = true) :
    ∃ x ∈ Icc (l:ℝ) (h:ℝ), stamp (v x) = T := by
  have h₁ : (l:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨Rat.cast_nonneg.mpr hl,by exact_mod_cast ho.trans hh⟩
  have h₂ : (h:ℝ) ∈ Icc (0:ℝ) 1 := ⟨Rat.cast_nonneg.mpr (hl.trans ho),by exact_mod_cast hh⟩
  have h₀ := Rat.cast_le (K := ℝ) |>.mpr ho
  have hc : Continuous (fun x => stamp (v x)) :=
    (hv.snd.snd.inv₀ (fun x => (hp x).ne')).mul hv.snd.fst
  simp only [straddles,Bool.or_eq_true,Bool.and_eq_true] at hs
  rcases hs with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · exact intermediate_value_Icc h₀ hc.continuousOn (show T ∈ Icc (stamp (v l)) (stamp (v h)) from
      ⟨((residual_neg (hp _)).mp (clock_neg hu (ha _) h₁ (hb _ h₁) h₃)).le,
       ((residual_pos (hp _)).mp (clock_pos hu (ha _) h₂ (hb _ h₂) h₄)).le⟩)
  exact intermediate_value_Icc' h₀ hc.continuousOn (show T ∈ Icc (stamp (v h)) (stamp (v l)) from
    ⟨((residual_neg (hp _)).mp (clock_neg hu (ha _) h₂ (hb _ h₂) h₄)).le,
     ((residual_pos (hp _)).mp (clock_pos hu (ha _) h₁ (hb _ h₁) h₃)).le⟩)

end Local

end ThreeBody.Space
