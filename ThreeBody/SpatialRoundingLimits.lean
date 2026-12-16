module

public import ThreeBody.SpatialRoundingBudget

/-! # A universal relative bound on the number of failed refinements -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

/-- An earlier rounding boundary is now a grid point. If this finer grid
lost the distinction, the common code must be that grid point. -/
lemma center (hl : 0≤l) (hr : l≤r) (ha : nearest a l<nearest a r)
    (hb : b=2*m*a) (hm : 0<m) (he : nearest b l=nearest b r) :
    ∃ t : ℕ, m≤t ∧ nearest b l=t ∧ nearest b r=t := by
  obtain ⟨z,h₁,h₂⟩ := line (hl.trans hr) ha
  let t := m*(2*z+1)
  have hx : (b:ℚ)*l<t := by
    rw [hb]
    simp only [t,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    linarith only [mul_lt_mul_of_pos_left h₁ (by positivity : (0:ℚ)<m)]
  have hy : (t:ℚ)≤b*r := by
    rw [hb]
    simp only [t,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℚ) m)]
  have hu : nearest b l<t+1 := by
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    linarith only [hx]
  have hv : t≤nearest b r := Nat.le_floor (by linarith only [hy])
  exact ⟨t,Nat.le_mul_of_pos_right m (by omega),by omega,by omega⟩

theorem lost (hl : 0<l) (hr : l<r) (ha : nearest a l<nearest a r)
    (hb : b=2*m*a) (hm : 0<m) (he : nearest b l=nearest b r) :
    2*(m:ℚ)*(r-l) < l+r := by
  obtain ⟨t,ht,h₁,h₂⟩ := center hl.le hr.le ha hb hm he
  have hx : (t:ℚ)≤b*l+1/2 := h₁ ▸ (Nat.floor_le (by positivity : 0≤(b:ℚ)*l+1/2))
  have hy : (b:ℚ)*r+1/2<t+1 := by
    rw [←h₂]
    exact Nat.lt_floor_add_one _
  have hz := mul_le_mul_of_nonneg_right (show (m:ℚ)≤t by exact_mod_cast ht) (sub_nonneg.mpr hr.le)
  linarith only [hz,mul_lt_mul_of_pos_right hy hl,mul_le_mul_of_nonneg_right hx (hl.trans hr).le]

theorem far (hl : 0<l) (hr : l<r) (ha : nearest (2^i) l<nearest (2^i) r)
    (hn : 0<n) (hp : l+r≤(2:ℚ)^n*(r-l)) :
    nearest (2^(i+n)) l<nearest (2^(i+n)) r := by
  obtain ⟨m,he⟩ := refine_scale (show 0<n from hn)
  rw [pow_zero,mul_one] at he
  have hm : 0<m := by
    have : 0<2^n := by positivity
    omega
  apply (ordered _ hr.le).lt_of_ne
  intro hh
  have hh' := lost hl hr ha (show 2^(i+n)=2*m*2^i by rw [pow_add,he,Nat.mul_comm]) hm hh
  apply hp.not_gt
  have ht : (2:ℚ)^n=2*m := by exact_mod_cast he
  rwa [ht]

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
