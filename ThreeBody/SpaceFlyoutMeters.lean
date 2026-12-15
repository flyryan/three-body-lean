module

public import ThreeBody.SpaceFlyoutReport
public import ThreeBody.SpaceFlyoutFinder

/-! # An executable signed-margin test at arbitrary energy -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau Arithmetic
namespace Enclosures
namespace Partition

open Detect (positive positive_sound positive_eventual sqN val_square look vec_look)
open Tidal.Ejection (Journey journey)
open Tidal.BoundedPair (Outcome Report Signal)

variable {M : Masses} {e t u : ℝ} {z : ℝ → Phase} {D : Set ℝ}
  {Q V P Z : Triple3} {f : ℝ → Triple3} {s : System} {m n : ℕ}

local infixl:70 " *ₙ " => Number.times
local infixl:65 " +ₙ " => Number.plus
local infixl:65 " -ₙ " => Number.minus

structure Scores where
  size : Number
  out : Number
  fast : Number
  room : Number
  surplus : Number

def Scores.pass (a : Scores) (n : ℕ) : Bool :=
  positive a.size n && positive a.out n && positive a.fast n &&
  positive a.room n && positive a.surplus n

def Scores.Positive (a : Scores) : Prop :=
  0 < a.size.val ∧ 0 < a.out.val ∧ 0 < a.fast.val ∧ 0 < a.room.val ∧ 0 < a.surplus.val

lemma Scores.sound {a : Scores} (h : a.pass n = true) : a.Positive := by
  simp only [pass,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hb,hc⟩,hd⟩,he⟩,hf⟩
  exact ⟨positive_sound hb,positive_sound hc,positive_sound hd,positive_sound he,positive_sound hf⟩

lemma Scores.eventual {a : Scores} (h : a.Positive) : ∀ᶠ k in atTop, a.pass k = true := by
  obtain ⟨b,c,d,r,s⟩ := h
  filter_upwards [positive_eventual b,positive_eventual c,positive_eventual d,
    positive_eventual r,positive_eventual s] with n hb hc hd hr hs
  simp only [pass,hb,hc,hd,hr,hs,Bool.and_self]

def differences (a p m n e w b V D : Number) : Scores :=
  let Q := sqN D
  let P := sqN p
  let J := a *ₙ Q -ₙ known 2 *ₙ e *ₙ m *ₙ p *ₙ V
  ⟨V -ₙ sqN (known 2 *ₙ p) *ₙ b,D,
    sqN Q -ₙ sqN (known 4 *ₙ n *ₙ (P *ₙ p)) *ₙ V,J,
    sqN J -ₙ sqN (known 4 *ₙ w *ₙ m *ₙ P) *ₙ V⟩

lemma differences_iff (a p m n e w b V D : Number) :
    (differences a p m n e w b V D).Positive ↔
    Tidal.BoundedPair.Five a.val p.val m.val n.val e.val w.val b.val V.val D.val := by
  have hi : p.val^2*p.val = p.val^3 := by ring
  simp only [differences,Scores.Positive,val_square,Number.val_times,Number.val_minus,
    Number.val_known,Rat.cast_ofNat,sub_pos,hi]
  constructor
  · rintro ⟨u,v,x,y,z⟩
    exact ⟨u,v,x,sub_pos.mpr y,z⟩
  exact fun h => ⟨h.size,h.out,h.fast,sub_pos.mp h.room,h.surplus⟩

/-- Position, surviving velocity and conserved centered energy. -/
def measure (s : System) (H : Number) (X : Trio) (W : Point) : Scores :=
  let y := look s X
  let x := diff3 X.2.2 X.2.1
  let w := s.coeff s.a s.b +ₙ s.coeff s.b s.c +ₙ s.coeff s.a s.c
  differences s.a (s.b +ₙ s.c) s.total (s.g *ₙ s.total) H w
    (numbers.dot3 x x) (numbers.dot3 y y) (numbers.dot3 y W)

theorem measure_iff (s : System) (H : Number) (X : Trio) (W : Point) :
    (measure s H X W).Positive ↔ Tidal.BoundedPair.Test s.physical H.val (points X) (vec W) := by
  simp only [measure,differences_iff,val_dot3,vec_diff3,vec_look,Number.val_plus,
    Number.val_times,s.val_total,System.coeff]
  rfl

end Partition
end Enclosures

end ThreeBody.Space
