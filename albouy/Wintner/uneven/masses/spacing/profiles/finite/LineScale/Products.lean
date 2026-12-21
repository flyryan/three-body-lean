module

public import LineScale.Fits

@[expose] public section
namespace LineScale
noncomputable section
open LineDigits Finset
variable {R : Type} [Field R] [CharZero R]
variable {q : Model R} {b c d : Bool} {a f : Series R}
  {x y : Family} {i : ℕ}


omit [CharZero R] in
lemma Match.cross (g : Match q b (gain R) x a i) (k : Match q c (gain R) y f i)
    (p : 0<i) (v : Side b c d) :
    Same q d (fun j=>LineDigits.cross i (x j) (y j)) (gain R i*cv a f i) := by
  rw [cv_split _ _ p]
  exact (((v.mult (g.base small0) (k i le_rfl)).add
    (v.mult (g i le_rfl) (k.base small0))).add
    (Match.interior (g.cut (Nat.sub_le i 1)) (k.cut (Nat.sub_le i 1)) v)).cast (by ring1)

omit [CharZero R] in
lemma Match.fullMid (g : Match q b (gain R) x a (i-1)) (k : Match q c (full R) y f (i-1))
    (v : Side b c d) :
    Same q d (fun j=>LineDigits.interior i (x j) (y j))
      (4*gain R i*mid i (fun j=>a j*f (i-j))) := by
  rw [mid,mul_sum]
  unfold LineDigits.interior
  apply Same.total (g:=fun j=>4*gain R i * (a j*f (i-j)))
  intro j p t
  have l : j<i:=by omega
  refine (v.mult ((Same.lit (4*i*pairs i j)).mul (g j t)) (k (i-j) (by omega))).cast ?_
  rw [full,ite_eq_right (by omega),←gain_prod p l]
  push_cast
  ring1

omit [CharZero R] in
lemma Match.mixed (g : Match q b (gain R) x a i) (k : Match q c (full R) y f i)
    (p : 0<i) (v : Side b c d) :
    Same q d (fun j=>LineDigits.mixed i (x j) (y j)) (4*gain R i*cv a f i) := by
  rw [cv_split _ _ p]
  refine (((v.mult (g.base small0) (k i le_rfl)).add
    (v.mult ((Same.lit 4).mul (g i le_rfl)) (k.base large0))).add
    (Match.fullMid (g.cut (Nat.sub_le i 1)) (k.cut (Nat.sub_le i 1)) v)).cast ?_
  rw [full,ite_eq_right p.ne']
  push_cast
  ring1

lemma Match.halfMid (g : Match q false (gain R) x a (i-1))
    (k : Match q false (gain R) y f (i-1))
    (p : 0<i) (z : a 0=0) (l : f 0=0) :
    Same q false (fun j=>LineDigits.interior i (x j) (y j) 2)
      (gain R i*(cv a f i/2)) := by
  rw [cv_split _ _ p,z,l,zero_mul,mul_zero,add_zero,zero_add,
    div_eq_mul_inv,←mul_assoc,mid,mul_sum,sum_mul]
  unfold LineDigits.interior
  apply Same.total (g:=fun j=>gain R i * (a j*f (i-j)) * (2:R)⁻¹)
  intro j m t
  have h : j<i:=by omega
  refine (((Same.lit (2*i*pairs i j)).mul (g j t)).mul (k (i-j) (by omega))).cast ?_
  rw [←gain_prod m h]
  push_cast
  ring1

omit [CharZero R] in
lemma Match.inside (g : Match q b (gain R) x a (i-1)) (k : Match q c (gain R) y f (i-1))
    (p : 0<i) (z : a 0=0) (l : f 0=0) (v : Side b c d) :
    Same q d (fun j=>LineDigits.interior i (x j) (y j)) (gain R i*cv a f i) := by
  rw [cv_split _ _ p,z,l,zero_mul,mul_zero,add_zero,zero_add]
  exact g.interior k v

end

end LineScale
