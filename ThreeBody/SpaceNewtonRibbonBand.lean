module

public import ThreeBody.SpaceNewtonRibbonPhysical
public import ThreeBody.SpaceNewtonEventEpisodes

/-! # Separating the close approaches by fixed rational times for the full parameter interval -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}

/-- A compact projection of a checked panel, independent of the start,
visit flag and uncertainty radius. It is NOT a certificate on its own. -/
structure Band where
  span : Coeff
  wide : Bool

def band (R : ℕ) (w : Piece) : Band :=
  ⟨w.panel.span, allPairs fun p => decide (3/5 ≤ (pick p w.panel.optics).guard R)⟩

def under (R : ℕ) (l : Coeff) : ℚ := (lo l:ℚ) / R
def over (R : ℕ) (l : Coeff) : ℚ := (cost l:ℚ) / R

def Band.covers (R : ℕ) (l : Coeff) (r : ℚ) (a : Band) : Bool :=
  a.wide && decide (over R l ≤ r ∧ r ≤ under R (plus l a.span))

def guarded (R : ℕ) (r : ℚ) : Coeff → List Band → Bool
  | _, [] => false
  | l, a::as => a.covers R l r || guarded R r (plus l a.span) as

lemma under_ok (R : ℕ) (l : Coeff) (hx : |x| ≤ 1) :
    (under R l:ℝ) ≤ timeValue R l x := by
  rw [under,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,timeValue]
  exact div_le_div_of_nonneg_right (lo_le _ hx) (by positivity)

lemma over_ok (R : ℕ) (l : Coeff) (hx : |x| ≤ 1) :
    timeValue R l x ≤ (over R l:ℝ) := by
  rw [over,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,timeValue]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans (eval_cost _ hx)) (by positivity)

variable {w₀ : Piece} {ws : List Piece} {s₀ s₁ : State}
variable (hl : C.model.Matches M₀) (hn : Tight.Nearby C.model C.perturb M)
  (H : Dynamics M F) (hx : |x| ≤ 1)
include hl hn H hx

lemma Paid.wall (hg : Paid C b₁ w₀.panel r₁) (hb : At C.size b₁ x F)
    (hs : (band C.size w₀).covers C.size b₁.clock r₀ = true) : Safe F r₀ := by
  obtain ⟨hwide,hy⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨ha,hb'⟩ := of_decide_eq_true hy
  have h₁ : b₁.time C.size x ≤ (r₀:ℝ) :=
    (over_ok C.size b₁.clock hx).trans ((Rat.cast_le (K:=ℝ)).mpr ha)
  have h₂ : (r₀:ℝ) ≤ (b₁.after w₀.panel r₁.dq r₁.dv).time C.size x :=
    ((Rat.cast_le (K:=ℝ)).mpr hb').trans (under_ok _ _ hx)
  rw [time_advance] at h₂
  obtain ⟨t,ht,he⟩ := affine_inside (hg.fence.span_pos hx) ⟨h₁,h₂⟩
  intro i
  have hlow := (hg.readout hl hn H hx hb i).floor t ht
  rw [←he]
  refine le_trans ?_ hlow
  change allPairs (fun p => decide (3/5 ≤ (pick p w₀.panel.optics).guard C.size)) = true at hwide
  have hc : (3/5:ℚ) ≤ (pick i w₀.panel.optics).guard C.size :=
    of_decide_eq_true (allPairs_ok hwide i)
  simpa using (Rat.cast_le (K:=ℝ)).mpr hc

theorem guarded_ok (hb : At C.size s₀.base x F)
    (hs : ws.foldlM (step C) s₀ = some s₁)
    (hc : guarded C.size r₀ s₀.base.clock (ws.map (band C.size)) = true) :
    Safe F r₀ := by
  induction ws generalizing s₀ with
  | nil => contradiction
  | cons w ws ih =>
    rw [List.foldlM_cons] at hs
    obtain ⟨mid,hstep,ht⟩ := Option.bind_eq_some_iff.mp hs
    have hat := (step_ok hl hn H hx hb hstep).1
    obtain ⟨r,ha,ht'⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨rest,_,he⟩ := Option.bind_eq_some_iff.mp ht'
    cases Option.some.inj he
    rw [List.map_cons,guarded] at hc
    rcases Bool.or_eq_true_iff.mp hc with hh | hh
    · exact Paid.wall (w₀:=w) hl hn H hx (purchase_ok ha) hb hh
    exact ih hat ht hh

end Ribbon

end Newton

end ThreeBody.Space
