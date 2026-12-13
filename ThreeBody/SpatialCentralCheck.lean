module

public import ThreeBody.SpatialForceLines

/-! # Equivalence of the exact force test and the central configuration equation -/
@[expose] public section
open Set Real
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Space.Horizon.RadialTime

variable {p : Parameters} {Q V : Triple 3} {A B C J : Vec 3}

lemma central_vector (p : Parameters) (Q : Triple 3) :
    p.central Q = true ↔
      p.real.spread (embed Q) • p.real.accel (embed Q) +
        p.real.binding (embed Q) • centered p.real (embed Q) = 0 := by
  simp only [central,Bool.and_eq_true,balanced_iff,first_force,second_force,third_force,
    sub_cast,bary_cast,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_zero,Prod.snd_zero,and_assoc]
  rfl

lemma force_scale (a b : Triple3) {i : ℝ} (hi : 0 < i) (v : ℝ) :
    i • a + v • b = 0 ↔ a = (-v/i) • b := by
  rw [add_eq_zero_iff_eq_neg]
  conv_rhs => rw [← (smul_right_injective _ hi.ne').eq_iff]
  rw [smul_smul,mul_div_cancel₀ _ hi.ne',neg_smul]

theorem central_iff (p : Parameters) (hx : Sundman.ordinary (embed Q)) :
    p.central Q = true ↔
      p.real.accel (centered p.real (embed Q)) =
        (-p.real.binding (embed Q)/p.real.spread (embed Q)) • centered p.real (embed Q) := by
  rw [central_vector,force_scale _ _ (Sundman.size_pos p.real hx)]
  have ha := shift_accel p.real (p.real.center (embed Q)) (centered p.real (embed Q))
  rw [ThreeBody.Space.restore] at ha
  rw [ha]

end ThreeBody.Exact.Parameters
