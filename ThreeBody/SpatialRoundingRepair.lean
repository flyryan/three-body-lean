module

public import ThreeBody.SpatialRoundingSeparate

/-! # Decoding any scalar observation from a guaranteed interval -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

variable {X Y : Type*} {measure : X → ℚ} {goal : X → Y}
variable {A B : ℕ → Y} {z : X}

/-- Run a correct rule at any one of two scales that assigns a common
code to both ends of the permitted interval. -/
def recover (a b : ℕ) (A B : ℕ → Y) (l r : ℚ) : Y :=
  if nearest a l=nearest a r then A (nearest a l) else B (nearest b l)

def Reads (measure : X → ℚ) (goal : X → Y) (a : ℕ) (F : ℕ → Y) : Prop :=
  ∀ z, F (nearest a (measure z))=goal z

def Enough (measure : X → ℚ) (goal : X → Y) (a : ℕ) : Prop :=
  ∃ F, Reads measure goal a F

lemma constant (ha : nearest a l=nearest a r) (hl : l≤q) (hr : q≤r) :
    nearest a l=nearest a q :=
  le_antisymm (ordered a hl) ((ordered a hr).trans ha.ge)

theorem recovered (h₀ : 0≤measure z) (ha : Reads measure goal a A)
    (hb : Reads measure goal b B) (he : b=2*m*a)
    (hl : l≤measure z) (hr : measure z≤r) (hw : 2*(b:ℚ)*(r-l)≤1) :
    recover a b A B l r=goal z := by
  unfold recover
  split
  · rename_i h
    rw [constant h hl hr,ha z]
  rename_i hn
  have h := hl.trans hr
  have ht : nearest b l=nearest b r := by
    by_contra hc
    exact hw.not_gt (twice (h₀.trans hr) ((ordered a h).lt_of_ne hn)
      ((ordered b h).lt_of_ne hc) he)
  rw [constant ht hl hr,hb z]

theorem noisy (h₀ : ∀ z, 0≤measure z) (ha : Enough measure goal a)
    (hb : Enough measure goal b) (he : b=2*m*a) (hp : 0<b) :
    ∃ H : ℚ → Y, ∀ z p, |p-measure z|≤1/(4*(b:ℚ)) → H p=goal z := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  let e : ℚ := 1/(4*(b:ℚ))
  refine ⟨fun p => recover a b A B (p-e) (p+e),fun z p hx => ?_⟩
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  apply recovered (h₀ z) hA hB he
  · unfold e;linarith only [hr]
  · unfold e;linarith only [hl]
  exact le_of_eq (by unfold e;field_simp;ring)

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
