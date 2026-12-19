module

public import Chords.Force

/-! Mass balance and the strict first moment along each occupied direction. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

variable [Fintype ι]

def work (m z g : ι→F) := ∑ i,m i * z i * g i

omit [IsStrictOrderedRing F] in
theorem work_pair (m x y z : ι→F) (r : F) :
    -2 * work m z (load m x y r) =
      ∑ i, ∑ j,m i*m j*((z j-z i) * part x y r i j) := by
  rw [show (-2:F)*work m z (load m x y r) =
      -(work m z (load m x y r))-work m z (load m x y r) by ring]
  simp only [work,load,mul_sum]
  conv_lhs => arg 1; arg 1; rw [sum_comm]
  rw [←sum_neg_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_neg_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [flip_part x y r i j]
  ring

theorem work_free (m x y z : ι→F) (r : F)
    (g : ∀ i j, (z j-z i)*part x y r i j=0) :
    work m z (load m x y r)=0 := by
  have h := work_pair m x y z r
  simp only [g,mul_zero,sum_const_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem work_one (m x y : ι→F) (r : F) :
    work m (fun _ => 1) (load m x y r)=0 :=
  work_free m x y _ r fun _ _ => by rw [sub_self,zero_mul]

theorem work_slope (m x y : ι→F) (r : F) :
    work m (slope x y r) (load m x y r)=0 :=
  work_free m x y _ r (constant_on x y r)

theorem work_negative (M : ∀ i,0<m i) (s : slope x y r i=slope x y r j)
    (e : x i≠x j) : work m x (load m x y r)<0 := by
  have g (i j) := mul_nonneg (mul_pos (M i) (M j)).le (moment x y r i j)
  have p : 0<(x i-x j)*part x y r j i := by
    rw [part,ite_eq_left s,kick,←mul_assoc]
    have d := sub_ne_zero.mpr e
    exact mul_pos (mul_self_pos.mpr d) (pow_pos (inv_pos.mpr (abs_pos.mpr d)) 3)
  have q : 0 < -2 * work m x (load m x y r) := by
    rw [work_pair]
    refine sum_pos' (fun a _ => sum_nonneg (fun b _ => g a b))
      ⟨j,mem_univ j,sum_pos' (fun b _ => g j b) ⟨i,mem_univ i,?_⟩⟩
    exact mul_pos (mul_pos (M j) (M i)) p
  linarith

end Chords
