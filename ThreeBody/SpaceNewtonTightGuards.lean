module

public import ThreeBody.SpaceNewtonTightSeparated

/-! # Reconstruct three usable lower distances from the integer coefficients. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Tight
variable {i₀ i₁ j₀ j₁ q₀ q₁ q₂ q₃ q₄ C D₀ : ℝ}

open Local
variable {M₀ : Masses} {L : Law} {g : Panel} {δ ε γ eQ eV T : ℚ}
  {gs : List Panel} {ms : List Report} {B₀ B₁ : Box} {R : ℕ}
  {cuts : Fin (ms.length+1) → ℚ} {ws : Fin ms.length → Surface.Ports}

variable {a b c l r : ℝ}

/-- Three polynomials of squared edge lengths, re-used for the residual. -/
def squares (g : Panel) : Vec :=
  let d := directed g.pos
  (squareZ d.1, squareZ d.2.1, squareZ d.2.2)

def guard (g : Panel) (q : Coeff) : ℚ :=
  max g.gap ((Nat.sqrt (low q).toNat:ℚ)/g.scale - 2*g.dq)

def clearances (g : Panel) (s : Vec) :=
  let r := g.gap+2*g.dq
  clearance g.scale r s.1 g.poles.1 &&
    clearance g.scale r s.2.1 g.poles.2.1 &&
      clearance g.scale r s.2.2 g.poles.2.2

theorem clearances_eq (g : Panel) :
    clearances g (squares g) = pairChecks g.scale (g.gap+2*g.dq) g.pos g.poles := rfl

lemma guard_pos (hg : 0 < g.gap) (q : Coeff) : (0:ℝ) < guard g q :=
  Rat.cast_pos.mpr (hg.trans_le (le_max_left _ _))

lemma leg {z : Vec} {w : Coeff} (hr : 0 < g.scale)
    (h : clearance g.scale (g.gap+2*g.dq) (squareZ z) w = true)
    (hx : x ∈ Icc (0:ℝ) 1) :
    (guard g (squareZ z):ℝ) + 2*g.dq ≤ ‖(g.scale:ℝ)⁻¹ • vec z x‖ := by
  have hn : 0 ≤ low (squareZ z) := by
    have hh := (sq_nonneg _).trans (of_decide_eq_true h).1
    exact_mod_cast hh
  have hu : ((Nat.sqrt (low (squareZ z)).toNat:ℕ):ℝ)^2 ≤ (low (squareZ z):ℝ) := by
    have hq := Nat.sqrt_le (low (squareZ z)).toNat
    rw [sq]
    exact_mod_cast (show ((Nat.sqrt (low (squareZ z)).toNat:ℤ) *
      (Nat.sqrt (low (squareZ z)).toNat:ℤ)) ≤ low (squareZ z) by
        simpa only [Nat.cast_mul,Int.toNat_of_nonneg hn] using
          (Int.ofNat_le.mpr hq))
  have hv := lower_square (U := z) (d := (Nat.sqrt (low (squareZ z)).toNat:ℝ)/g.scale) hr
    (by rw [mul_div_cancel₀ _ (by exact_mod_cast hr.ne' : (g.scale:ℝ) ≠ 0)]; exact hu) hx
  have hm := (pair_ok hr h hx).1
  rw [guard,Rat.cast_max, ←max_add_add_right]
  push_cast at hm ⊢
  exact max_le hm (by simpa only [sub_add_cancel] using hv)

theorem guarded (hr : 0 < g.scale) (h : clearances g (squares g) = true)
    (hx : x ∈ Icc (0:ℝ) 1) :
    let v := squares g
    Separated (g.path x) ((guard g v.1:ℝ)+2*g.dq)
      ((guard g v.2.1:ℝ)+2*g.dq) ((guard g v.2.2:ℝ)+2*g.dq) := by
  rw [clearances_eq] at h
  simp only [pairChecks,Bool.and_eq_true] at h
  let d := curve g.scale (directed g.pos) x
  let v := squares g
  have hh : (guard g v.1:ℝ)+2*g.dq ≤ ‖d.1‖ ∧
      (guard g v.2.1:ℝ)+2*g.dq ≤ ‖d.2.1‖ ∧ (guard g v.2.2:ℝ)+2*g.dq ≤ ‖d.2.2‖ :=
    ⟨leg hr h.1.1 hx,leg hr h.1.2 hx,leg hr h.2 hx⟩
  unfold d at hh
  rw [directed_eq] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2⟩

end Tight

end Newton

end ThreeBody.Space
