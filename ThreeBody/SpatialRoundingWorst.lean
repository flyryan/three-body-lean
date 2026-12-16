module

public import ThreeBody.SpatialRoundingLimits

/-! # A choice of units attaining the relative limit -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

theorem first (hl : 0<l) (hr : l<r) (hs : l+r=1) : nearest 1 l<nearest 1 r := by
  apply split_at (j:=0) hl.le <;> push_cast <;> linarith only [hr,hs]

lemma together (hl : 0<l) (hr : l<r) (hs : l+r=1)
    (hg : (2:ℚ)*m*(r-l)<1) : nearest (2*m) l=nearest (2*m) r := by
  have ht := congrArg (fun z : ℚ => (m:ℚ)*z) hs
  have hx : m≤nearest (2*m) l := by
    apply Nat.le_floor
    push_cast
    linarith only [ht,hg]
  have hy : nearest (2*m) r<m+1 := by
    have hh := hl.trans hr
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    linarith only [ht,hg]
  exact (ordered (2*m) hr.le).antisymm (Nat.le_trans (Nat.le_of_lt_succ hy) hx)

theorem extreme (hl : 0<l) (hr : l<r) (hs : l+r=1) :
    nearest (2^n) l<nearest (2^n) r ↔ n=0 ∨ 1≤(2:ℚ)^n*(r-l) := by
  have ha := first hl hr hs
  rcases n with _|n
  · simpa using ha
  have hn : 0<n+1 := by omega
  simp only [Nat.succ_ne_zero,false_or]
  constructor
  · intro he
    by_contra! hu
    rw [pow_succ'] at he hu
    exact he.ne (together hl hr hs (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hu))
  intro hx
  simpa only [zero_add] using far (i:=0) hl hr (by simpa using ha) hn (by rwa [hs])

theorem unit_choice (hl : 0<l) (hr : l<r) :
    nearest (2^n) (l/(l+r)) < nearest (2^n) (r/(l+r)) ↔
      n=0 ∨ l+r≤(2:ℚ)^n*(r-l) := by
  have hp := hl.trans hr
  have ht : 0<l+r := by positivity
  rw [extreme (div_pos hl ht) (div_lt_div_of_pos_right hr ht)
    (by rw [←add_div,div_self ht.ne'])]
  rw [←sub_div,←mul_div_assoc,le_div_iff₀ ht,one_mul]

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
