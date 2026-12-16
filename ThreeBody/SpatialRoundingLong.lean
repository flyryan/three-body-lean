module

public import ThreeBody.SpatialRoundingScale

/-! # No uniform limit on consecutive failed rounded measurements -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

variable {B : Box} {δ α β γ : ℝ}

lemma scale_size (h : Diagram δ α β γ) (ht : Box.Ready D δ B) :
    112*D < factor B ∧ factor B < 114*D^2 := by
  obtain ⟨hl,hr⟩ := within h ht
  have hu := ht.u
  have hv := ht.v
  have h₁ : 56*B.u≤B.l := by
    rw [Box.left,le_div_iff₀ (by positivity)] at hl
    exact_mod_cast hl
  have h₂ : B.r≤57*B.v := by
    rw [Box.right,div_le_iff₀ (by positivity)] at hr
    exact_mod_cast hr
  have hm : D≤B.u*B.v := by
    have ha := Nat.mul_le_mul_right (B.v-1) (show 1≤B.u from hu)
    rw [one_mul,Nat.mul_sub,Nat.mul_one] at ha
    have hn := Nat.le_mul_of_pos_right B.u hv
    have hx := ht.done
    omega
  have ht' : B.u*B.v≤D^2 := by
    rw [sq]
    exact Nat.mul_le_mul ht.u_bound ht.v_bound
  unfold factor
  constructor
  · linarith only [ht.det,hm,Nat.mul_le_mul_right B.v h₁]
  linarith only [ht.det,ht',Nat.mul_le_mul_left B.u h₂]

theorem blocks (hg : 0<G) (k : ℕ) :
    ∃ D : ℕ, 0<D ∧ ∃ u : ℚ, 0<u ∧ InUnits G D u 0 ∧
      (∀ n, 1≤n → n≤k → ¬InUnits G D u n) ∧
      (∀ n, 2*k+7≤n → InUnits G D u n) := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  have hd : 0<2^k := by positivity
  have ht := ready hd h
  obtain ⟨hl,hr⟩ := scale_size h ht
  refine ⟨_,hd,_,sum_pos ht,(centered h ht hg).mpr (.inl rfl),?_,?_⟩
  · intro n hu hn hs
    have hy := ((centered h ht hg).mp hs).resolve_left (by omega)
    have hm := Nat.pow_le_pow_right (by decide : 0<2) hn
    omega
  intro n hn
  apply (centered h ht hg).mpr
  apply Or.inr
  refine hr.le.trans (le_trans ?_ (Nat.pow_le_pow_right (by decide : 0<2) hn))
  rw [pow_add,Nat.mul_comm 2 k,pow_mul,Nat.mul_comm _ (2^7)]
  exact Nat.mul_le_mul_right _ (by decide)

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
