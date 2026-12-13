module

public import ThreeBody.SpatialBrackets

/-! # Every physical time fits strictly inside a final half step -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Steps

variable {v w : ℝ → Sphere} {A B : Sphere} {N j : ℕ} {b d ε δ : ℝ}

variable {l r : ℚ} {a₀ : ℕ → Sphere} {m bits : ℕ} {angles : ℕ → ℝ}

/-- A sequence of equal forward or backward steps. -/
def turn (back : Bool) := if back then -(1/2:ℝ) else 1/2

lemma turn_size (back : Bool) : |turn back| = 1/2 := by
  cases back <;> norm_num [turn]

def pitch (δ : ℝ) := expanded δ (1/2)

lemma pitch_pos (hd : 0 < δ) : 0 < pitch δ := by
  rw [pitch,←expanded_zero δ]
  exact expanded_strict hd (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)

lemma elapsed_const (δ u : ℝ) (m : ℕ) :
    elapsed δ (fun _ => u) m = (m:ℝ) * expanded δ u := by
  induction m with
  | zero => simp [elapsed]
  | succ m ih => rw [elapsed,ih]; push_cast; ring

def center (δ : ℝ) (back : Bool) (m : ℕ) :=
  elapsed δ (fun _ => turn back) m

lemma center_eq (δ : ℝ) (back : Bool) (m : ℕ) :
    center δ back m = if back then -((m:ℝ)*pitch δ) else (m:ℝ)*pitch δ := by
  cases back <;> simp only [center,elapsed_const,turn,pitch,expanded_neg,mul_neg,
    Bool.false_eq_true,ite_false,ite_true]

lemma short_residual (hd : 0 < δ) (h : |s| < pitch δ) :
    |compressed δ s| < 1/2 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  have he := expanded_compressed hd s
  have hm := (expanded_strict hd).monotoneOn
  have hi := abs_lt.mp (compressed_inside δ s)
  rw [abs_lt]
  constructor
  · by_contra! hn
    have hh := hm hi (show -(1/2:ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num) hn
    rw [he,expanded_neg] at hh
    exact hl.not_ge hh
  by_contra! hn
  have hh := hm (show (1/2:ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num) hi hn
  rw [he] at hh
  exact hr.not_ge hh

lemma cover_line (hd : 0 < δ) (s : ℝ) :
    ∃ back : Bool, ∃ m : ℕ, ∃ u : ℝ,
      |u| < 1/2 ∧ center δ back m + expanded δ u = s ∧ (m:ℝ) * pitch δ ≤ |s| := by
  let m : ℕ := ⌊|s| / pitch δ⌋₊
  have hp := pitch_pos hd
  have hl : (m:ℝ) * pitch δ ≤ |s| :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hh : |s| < ((m:ℝ) + 1)*pitch δ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have ha : ∃ back : Bool, |s-center δ back m| < pitch δ := by
    rcases le_total 0 s with hs|hs
    · refine ⟨false,?_⟩
      rw [center_eq,ite_eq_right (by decide : ¬false = true),abs_lt]
      rw [abs_of_nonneg hs] at hl hh
      constructor <;> linarith
    refine ⟨true,?_⟩
    rw [center_eq,ite_eq_left rfl,abs_lt]
    rw [abs_of_nonpos hs] at hl hh
    constructor <;> linarith
  obtain ⟨back,hb⟩ := ha
  exact ⟨back,m,_,short_residual hd hb,by rw [expanded_compressed hd,add_sub_cancel],hl⟩

theorem cover_flight (H : Run M e z) (hT : T ∈ lifetime M e z) :
    ∃ back : Bool, ∃ m : ℕ, ∃ u : ℝ, |u| < 1/2 ∧
      stamp (refocus M e z (center (width M e) back m) u) = T := by
  rw [←H.globe_range] at hT
  obtain ⟨s,rfl⟩ := hT
  obtain ⟨back,m,u,hu,he,_⟩ := cover_line (width_pos M e) s
  exact ⟨back,m,u,hu,by rw [refocus,he]⟩

end Steps

end ThreeBody.Space
