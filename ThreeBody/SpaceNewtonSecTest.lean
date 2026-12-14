module

public import ThreeBody.SpaceNewtonSecZoom

/-! # An independent streaming screen for the same sheets and targets. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

variable (hg : Paid C b₁ g r₁) (hc : Checked C m b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (HF : Dynamics M F) (HG : Dynamics M G)
  (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : Together C.size m b₁ x y F G)

def ticket (C : Setup) (b : Anchor) (g : Sheet) : Bill :=
  bid C.size (g.short C.size) (price C b g)

def issue (C : Setup) (η : ℚ) (m : ℕ) (b : Anchor) (ts : List Target)
    (w : Piece) : Option Bill :=
  let r := ticket C b w.panel
  if check C m b w.panel r then
    if w.event then
      match ts with
      | [] => none
      | p::_ => if Zoom C m w.panel r p η then some r else none
    else some r
  else none

def extra (C : Setup) (η : ℚ) (m : ℕ) (b : Anchor) (ts : List Target) :
    List Piece → Bool
  | [] => ts.isEmpty
  | w::ws =>
    match issue C η m b ts w with
    | none => false
    | some r => extra C η (m+1) (b.after w.panel r.dq r.dv)
        (if w.event then ts.tail else ts) ws

variable {w₀ : Piece} {ws : List Piece} {η : ℚ}

lemma same_bill (h : purchase C b₁ g = some r₁) : ticket C b₁ g = r₁ := by
  unfold purchase at h
  dsimp only at h
  split at h
  · exact Option.some.inj h
  contradiction

lemma extra_next (h : extra C η m b₁ ts (w₀::ws) = true)
    (hp : purchase C b₁ w₀.panel = some r₁) :
    Checked C m b₁ w₀.panel r₁ ∧
    (w₀.event = true → ∀ p ps, ts = p::ps → Zoom C m w₀.panel r₁ p η) ∧
    extra C η (m+1) (b₁.after w₀.panel r₁.dq r₁.dv)
      (if w₀.event then ts.tail else ts) ws = true := by
  simp only [extra,issue,same_bill hp] at h
  by_cases he : check C m b₁ w₀.panel r₁ = true
  · refine ⟨check_ok he,?_⟩
    rw [ite_eq_left he] at h
    cases ha : w₀.event with
    | false => simpa [ha] using h
    | true =>
      cases ts with
      | nil => simp [ha] at h
      | cons p ps =>
        by_cases hz : Zoom C m w₀.panel r₁ p η
        · simp only [ha,ite_true,hz,List.tail_cons] at h
          refine ⟨?_,h⟩
          intro _ q qs eq
          exact (List.cons.inj eq).1 ▸ hz
        simp [ha,hz] at h
  simp [he] at h

end Ribbon.Sec

end Newton

end ThreeBody.Space
