module

public import ThreeBody.SpaceFlyoutContactRead
public import ThreeBody.SpaceFlyoutRational

/-! # Evaluating the four scores with converging number enclosures -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau Arithmetic
namespace Enclosures
namespace Depart

open Detect (positive positive_sound positive_eventual sqN val_square look vec_look)
open Tidal.Ejection (Ejected Report Signal Journey journey)

variable {M : Masses} {e t u : ℝ} {z : ℝ → Phase} {D : Set ℝ}
  {Q V P Z : Triple3} {f : ℝ → Triple3} {s : System} {m n : ℕ}

local infixl:70 " *ₙ " => Number.times
local infixl:65 " +ₙ " => Number.plus
local infixl:65 " -ₙ " => Number.minus

structure Scores where
  left : Number
  right : Number
  out : Number
  radial : Number

def Scores.pass (a : Scores) (n : ℕ) : Bool :=
  positive a.left n && positive a.right n && positive a.out n && positive a.radial n

def Scores.Positive (a : Scores) : Prop :=
  0 < a.left.val ∧ 0 < a.right.val ∧ 0 < a.out.val ∧ 0 < a.radial.val

lemma Scores.sound {a : Scores} (h : a.pass n = true) : a.Positive := by
  simp only [pass,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hb,hc⟩,hd⟩,he⟩
  exact ⟨positive_sound hb,positive_sound hc,positive_sound hd,positive_sound he⟩

lemma Scores.eventual {a : Scores} (h : a.Positive) : ∀ᶠ k in atTop, a.pass k = true := by
  obtain ⟨b,c,d,r⟩ := h
  filter_upwards [positive_eventual b,positive_eventual c,positive_eventual d,positive_eventual r]
    with n hb hc hd hr
  simp only [pass,hb,hc,hd,hr,Bool.and_self]

def differences (p n h w ab ac V D : Number) : Scores :=
  let Q := sqN D
  let W := sqN w
  let H := sqN h
  ⟨H *ₙ ab -ₙ W,H *ₙ ac -ₙ W,D,
   sqN (h *ₙ Q) *ₙ V -ₙ sqN (known 2 *ₙ p *ₙ (w *ₙ Q +ₙ n *ₙ sqN p *ₙ V *ₙ h))⟩

lemma differences_iff (p n h w ab ac V D : Number) :
    (differences p n h w ab ac V D).Positive ↔
    Tidal.Ejection.Four p.val n.val h.val w.val ab.val ac.val V.val D.val := by
  simp only [differences,Scores.Positive,val_square,Number.val_times,Number.val_minus,
    Number.val_plus,Number.val_known,Rat.cast_ofNat,sub_pos]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,d⟩
  exact fun h => ⟨h.left,h.right,h.outward,h.radial⟩

/-- The three positions, the energy, and one scaled Jacobi velocity.
Each comparison uses ring operations only. -/
def measure (s : System) (H : Number) (X : Trio) (W : Point) : Scores :=
  let y := look s X
  let ab := diff3 X.2.1 X.1
  let ac := diff3 X.2.2 X.1
  let w := s.coeff s.a s.b +ₙ s.coeff s.b s.c +ₙ s.coeff s.a s.c
  differences (s.b +ₙ s.c) (s.g *ₙ s.total) H.negate w
    (numbers.dot3 ab ab) (numbers.dot3 ac ac) (numbers.dot3 y y) (numbers.dot3 y W)

theorem measure_iff (s : System) (H : Number) (X : Trio) (W : Point) :
    (measure s H X W).Positive ↔ Tidal.Ejection.Test s.physical H.val (points X) (vec W) := by
  simp only [measure,differences_iff,val_dot3,vec_diff3,vec_look,Number.val_plus,
    Number.val_times,Number.val_negate,s.val_total,System.coeff]
  rfl

end Depart
end Enclosures

end ThreeBody.Space
