module

public import Tilt.Hull
public import Tilt.Identity

@[expose] public section
noncomputable section
namespace Tilt
open IntermediateField
variable {F : Type} [Field F] {D : Derivation ℤ F F}
  {L : Type} [Field L] [Algebra L F] [CharZero L]
  {R w v a b c A B : F}

theorem implicit_alg (hb : ∀ t : L, D (algebraMap L F t) ∈ hull L v)
    (hr : R ∈ algebraicClosure L F) (ha : a ∈ algebraicClosure L F)
    (hb' : b ∈ algebraicClosure L F) (hc : c ∈ algebraicClosure L F)
    (hA : A ∈ algebraicClosure L F) (hB : B ∈ algebraicClosure L F)
    (spin : w*v = c) (dv : D v = A+B*v) (size : 2*R*D (D w) + v * D w + a*w + b = 0)
    (nv : v ≠ 0) (na : 4*R*c*A^2 ≠ 0) : w ∈ algebraicClosure L F := by
  let H := algebraicClosure L F
  let U := hull L v
  have hv : v ∈ U := Algebra.self_mem_adjoin_singleton H v
  have hd : D v ∈ U := dv.symm ▸ U.add_mem (capped v hA) (U.mul_mem (capped v hB) hv)
  have hdv := hull_deriv hb hd hd
  have hdc := alg_deriv hb hc
  have hdd := hull_deriv hb hd hdc
  have h₄ : (4 : F) ∈ H := by simp
  have h₂ : (2 : F) ∈ U := by simp
  have hi := H.neg_mem (H.inv_mem (H.mul_mem (H.mul_mem (H.mul_mem h₄ hr) hc) (pow_mem hA 2)))
  have lg : lower D R v c A B a b ∈ U := by
    unfold lower
    have h₁ := U.sub_mem (U.mul_mem hv hdd) (U.mul_mem (U.mul_mem h₂ hdc) hd)
    have h₃ := U.mul_mem (U.mul_mem (U.mul_mem h₂ (capped v hc)) (capped v hB))
      (U.add_mem hd (capped v hA))
    have h₅ := U.add_mem (U.sub_mem h₁ (U.mul_mem (capped v hc) hdv)) h₃
    have h₆ := U.mul_mem hv (U.sub_mem (U.mul_mem hv hdc) (U.mul_mem (capped v hc) hd))
    exact U.add_mem (U.add_mem (U.add_mem (U.mul_mem (U.mul_mem h₂ (capped v hr)) h₅) h₆)
        (U.mul_mem (capped v (H.mul_mem ha hc)) hv)) (U.mul_mem (capped v hb') (U.pow_mem hv 2))
  have ir := alg_of_recip nv (L:=L) (by
    rw [reciprocal spin dv size nv na]; exact U.mul_mem (capped v hi) lg)
  rw [show w = c/v from (eq_div_iff nv).mpr spin]
  exact H.div_mem hc ir

variable [Algebra ℝ F] {K : ℝ}

theorem Law.dv (s : Law D R w K a b c) (nv : D R ≠ 0) :
    D (D R) = 8*(R - algebraMap ℝ F K) + (3*(a-b)/c)*D R := by
  have : CharZero F := (RingHom.charZero_iff (algebraMap ℝ F).injective).mp inferInstance
  have nc : c ≠ 0 := by
    intro h
    exact mul_ne_zero s.wn nv (s.spin.trans (by rw [h]; ring))
  have nw := s.wn
  rw [s.curve]
  congr 1
  field_simp
  linear_combination -3*(a-b) * s.spin

theorem Law.alg (s : Law D R w K a b c)
    (ht : ∀ t : L, D (algebraMap L F t) ∈ hull L (D R))
    (hr : R ∈ algebraicClosure L F) (ha : a ∈ algebraicClosure L F)
    (hb : b ∈ algebraicClosure L F) (hc : c ∈ algebraicClosure L F)
    (hk : algebraMap ℝ F K ∈ algebraicClosure L F) : w ∈ algebraicClosure L F := by
  have : CharZero F := (RingHom.charZero_iff (algebraMap ℝ F).injective).mp inferInstance
  let H := algebraicClosure L F
  have h₈ : (8 : F) ∈ H := by simp
  have h₆ : (6 : F) ∈ H := by simp
  have h₃ : (3 : F) ∈ H := by simp
  have hd := s.diff
  have hA := H.mul_mem h₈ (H.sub_mem hr hk)
  by_cases hv : D R = 0
  · have nw := s.wn
    have g := s.curve
    rw [hv, map_zero] at g
    have h : w = -(8*(a-b)) / (8*(R-algebraMap ℝ F K)) := by
      apply (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hd))).mpr
      have eq := (eq_neg_of_add_eq_zero_right g.symm)
      field_simp at eq
      linear_combination 8 * eq
    rw [h]
    exact H.div_mem (H.neg_mem (H.mul_mem h₈ (H.sub_mem ha hb))) hA
  have nc : 8*c/3 ≠ 0 := by rw [← s.spin]; exact mul_ne_zero s.wn hv
  have nr := s.nz
  exact implicit_alg ht hr (H.sub_mem (H.mul_mem h₈ hk) (H.mul_mem h₆ hr))
    (H.mul_mem h₈ hb) (H.div_mem (H.mul_mem h₈ hc) h₃) hA (H.div_mem
      (H.mul_mem h₃ (H.sub_mem ha hb)) hc) s.spin (s.dv hv) s.size hv
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nr) nc)
      (pow_ne_zero _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hd))))

end Tilt
