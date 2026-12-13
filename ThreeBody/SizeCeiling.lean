module

public import ThreeBody.RateCeiling

/-! # A quadratic size bound on every zero-angular-momentum stretch -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

structure RegularPart (D : Euler ι) (T : ℝ) (P : Path E) : Prop where
  time : 0 < T
  flow : ∀ t ∈ Ico 0 T, Dynamics D 0 1 P t
  rank : ∀ t ∈ Ico 0 T, 0 < P.detGram t
  still : ∀ t ∈ Ico 0 T, ∀ u z, spin P u z t = 0

namespace RegularPart
variable (H : RegularPart D T P) {b : ℝ}
include H

lemma start : (0:ℝ) ∈ Ico 0 T := left_mem_Ico.mpr H.time

theorem fan : Fan D 0 1 T P :=
  ⟨one_pos,fun _ h => H.flow _ (Ioo_subset_Ico_self h),
    fun _ h => H.rank _ (Ioo_subset_Ico_self h),fun _ h => H.still _ (Ioo_subset_Ico_self h)⟩

lemma radial_form (ht : t ∈ Ico 0 T) : (P.tensor t).Q (P.x t) (P.y t) = P.radial t := by
  obtain ⟨hx,hy⟩ := P.representation (H.rank t ht) (H.still t ht)
  rw [Path.radial,hx,hy,Form.eval_inner]

variable (hb : 0 < b) (hc : ceiling (P.tensor 0) ≤ b)
include hb hc

lemma rate (ht : t ∈ Ioo 0 T) : (1+b*t)*P.radial t ≤ b*P.I t := by
  rw [← H.radial_form (Ioo_subset_Ico_self ht)]
  exact shifted H.fan (H.flow _ H.start) (H.rank _ H.start) hb hc ht _ _

theorem size (ht : t ∈ Ico 0 T) : P.I t ≤ (1+b*t)^2*P.I 0 := by
  have hp (u : ℝ) (hu : u ∈ Ico 0 T) : 0 < 1+b*u :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hb.le hu.1)
  let f := fun t => P.I t / (1+b*t)^2
  have hd (u : ℝ) (hu : u ∈ Ico 0 T) : HasDerivAt f
      ((2*P.radial u*(1+b*u)^2-P.I u*(2*(1+b*u)*b))/((1+b*u)^2)^2) u := by
    have hw := (H.flow u hu).inertia.div
      ((((hasDerivAt_id' u).const_mul b).const_add 1).pow 2) (pow_ne_zero 2 (hp u hu).ne')
    simpa using! hw
  have hm : AntitoneOn f (Ico 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    · rw [interior_Ico]
      exact fun u hu => (hd u (Ioo_subset_Ico_self hu)).differentiableAt.differentiableWithinAt
    rw [interior_Ico]
    intro u hu
    have ha := Ioo_subset_Ico_self hu
    rw [(hd u ha).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left (H.rate hb hc hu) (hp u ha).le]
  have hx := hm H.start ht ht.1
  simp only [f,mul_zero,add_zero,one_pow,div_one,div_le_iff₀ (sq_pos_of_pos (hp t ht))] at hx
  rw [mul_comm]
  exact hx

theorem radial_bound (ht : t ∈ Ioo 0 T) : P.radial t ≤ b*(1+b*t)*P.I 0 := by
  have hp := add_pos one_pos (mul_pos hb ht.1)
  apply le_of_mul_le_mul_left _ hp
  exact (H.rate hb hc ht).trans <| (mul_le_mul_of_nonneg_left
    (H.size hb hc (Ioo_subset_Ico_self ht)) hb.le).trans_eq (by ring)

end RegularPart

end ThreeBody.Brake
