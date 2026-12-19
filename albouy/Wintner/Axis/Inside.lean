module

public import Axis.Scene
public import Axis.Skew

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {s₀ : Finset ι} {X d w : ι → E} {P : E} {i j : ι}
open Finset
variable {f a c : ι→E} {ξ : E}


theorem Zone.square_mem (h : Zone v B) (e : x^2∈B) : x∈B := by
  have l : v x ≤ 1 := le_of_pow_le_pow_left₀ (n:=2) (by decide) zero_le
    (by rw [one_pow,←map_pow]; exact h.le e)
  obtain ⟨z,p,q⟩ := h.hit l
  have A := (Approx.of_error le_rfl q (h.le p)).pow 2
  have b := h.exact_of_near e (B.pow_mem p _) (A.error.trans_lt q)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with b'|b'
  · exact b'.symm ▸ p
  exact b'.symm ▸ B.neg_mem p

namespace Scene
variable (k : Scene v B s₀ X d w P ξ y f a c)
include k

theorem small₂ : v (ξ^2)<1 := by rw [map_pow]; exact pow_small k.l (by decide)
theorem localized (p : i∈s₀) : v (X i-f i)<1 := by
  rw [k.repr i p,add_sub_cancel_left]
  exact mulLittle (v.map_add_le (k.pole.h.le (k.ha i p))
    (boundedMul (k.pole.h.le (k.hc i p)) k.small.le)) k.small₂

theorem active_iff (p : i∈s₀) : v (d i)<1 ↔ f i^2=1 := by
  have h := k.pole.h
  have z := k.localized p
  have l := ((Approx.of_error le_rfl z (h.le (k.hf i p))).pow 2).error.trans_lt z
  constructor
  · intro q
    apply h.exact_of_near (B.pow_mem (k.hf i p) _) B.one_mem
    have e : v (1-(X i)^2)<1 := by rw [←k.pole.dist i p,map_pow];exact pow_small q (by decide)
    rw [v.map_sub_swap]
    simpa only [sub_add_sub_cancel] using v.map_add_lt e l
  intro q
  rw [q,v.map_sub_swap,←k.pole.dist i p,map_pow] at l
  by_contra! b
  exact l.not_ge (one_le_pow₀ b)

theorem nonzero (p : i∈s₀) (q : v (d i)<1) : a i≠0 := by
  have g := (k.active_iff p).mp q
  have e : v (X i-f i) ≥ v ξ^2 := by
    have eD := pow_le_pow_left₀ zero_le (k.least i p) 2
    rw [←map_pow v (d i),k.pole.dist i p,v.map_sub_swap,←g,sq_sub_sq,map_mul] at eD
    have b := v.map_add_le (k.pole.unit p q).le (k.pole.h.le (k.hf i p))
    exact eD.trans (by simpa only [one_mul] using mul_le_mul_left b (v (X i-f i)))
  intro bad
  rw [k.repr i p,add_sub_cancel_left,bad,zero_add,map_mul,map_pow] at e
  have z := mul_lt_mul_of_pos_right (mulLittle (k.pole.h.le (k.hc i p)) k.small) (pow_pos k.r 2)
  rw [one_mul] at z
  exact z.not_ge e
end Scene
end Axis
