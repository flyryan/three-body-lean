module

public import ThreeBody.ShapeBarrier
public import ThreeBody.TrialBounds

/-! # Bounding the dilation and its derivative by the potential -/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody
open Euler (Path)
open Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E} {F : Gaps} {T t L : ℝ}
variable {P : Path E}

/-- The energy factor is one for every zero or negative energy. -/
def Masses.shapeScale (M : Masses) (Q V : Bodies E) :=
  1+max 0 (2*M.energyOf Q V*√(M.spread Q)/kappa M)

lemma Masses.scale_ge (M : Masses) (Q V : Bodies E) : 1 ≤ M.shapeScale Q V :=
  le_add_of_nonneg_right (le_max_left _ _)

lemma Masses.scale_bound (M : Masses) (Q V : Bodies E) :
    2*M.energyOf Q V*√(M.spread Q) ≤ (M.shapeScale Q V-1)*kappa M := by
  rw [shapeScale,add_sub_cancel_left]
  exact (div_le_iff₀ (kappa_pos M)).mp (le_max_right _ _)

theorem Masses.scale_one (he : M.energyOf Q V ≤ 0) : M.shapeScale Q V = 1 := by
  have hh := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2 by norm_num) he)
    (sqrt_nonneg (M.spread Q))) (kappa_pos M).le
  rw [shapeScale,max_eq_left hh,add_zero]

namespace Flight
variable (H : Flight F.frame T P)
include H

lemma size_le_start (ht : t ∈ Ioo 0 T) (he : 0 ≤ P.h F.frame T) :
    P.I t ≤ P.I T := by
  have hk := H.inertia_cap ht
  have hl := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he ht.1.le) (sub_nonpos.mpr ht.2.le)
  have hi := H.positive_size (right_mem_Ioc.mpr H.time)
  have h' := mul_le_mul_of_nonneg_left ht.2.le (div_pos hi H.time).le
  rw [div_mul_cancel₀ _ H.time.ne'] at h'
  unfold Dilation.cap at hk
  linarith only [hk,hl,h']

lemma radial_limit (h : M.Represents F) (ht : t ∈ Ioo 0 T) (hl : 1 ≤ L)
    (hb : 2*P.h F.frame T*√(P.I T) ≤ (L-1)*kappa M) :
    F.frame.V (P.x t) (P.y t)+2*P.h F.frame T ≤ L*F.frame.V (P.x t) (P.y t) ∧
    P.radial t ^ 2 ≤ 2*L*P.I t*F.frame.V (P.x t) (P.y t) := by
  let U := F.frame.V (P.x t) (P.y t)
  have hi := H.positive_size (Ioo_subset_Ioc_self ht)
  have hs := sqrt_pos.mpr hi
  have hk : kappa M ≤ U*√(P.I t) := frame_minimum M h (H.regular ht)
  have hu : 0 < U := pos_of_mul_pos_left ((kappa_pos M).trans_le hk) hs.le
  have he : U + 2*P.h F.frame T ≤ L*U := by
    rcases le_total (P.h F.frame T) 0 with hn|hn
    · linarith only [hn,mul_le_mul_of_nonneg_right hl hu.le]
    apply le_of_mul_le_mul_right _ hs
    linarith only [mul_le_mul_of_nonneg_left (sqrt_le_sqrt (H.size_le_start ht hn))
      (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hn), hb,
      mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hl)]
  refine ⟨he,?_⟩
  have hh := P.kinetic_gap hi
  rw [H.speed ht] at hh
  have ha : 2*(U+P.h F.frame T) ≤ 2*L*U := by
    linarith only [he,mul_le_mul_of_nonneg_right hl hu.le]
  change P.radial t ^ 2 ≤ 2*L*P.I t*U
  exact hh.trans ((mul_le_mul_of_nonneg_left ha hi.le).trans_eq (by ring))

end Flight
end ThreeBody
