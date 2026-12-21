module

public import LineScale.Products

@[expose] public section
namespace LineScale
noncomputable section
open LineDigits Finset
variable {R : Type} [Field R] [CharZero R]
variable {q : Model R} {b c d : Bool} {a f : Series R}
  {x y : Family} {i : ℕ}


lemma Match.inverse (g : Match q false (gain R) x a i)
    (k : Match q false (full R) y f (i-1)) (r : ℕ)
    (p : 0<i) (l : f 0=1) :
    Same q false (fun j=>LineDigits.inverse i r (x j) (y j)) (full R i*invStep r a f i) := by
  rw [full,ite_eq_right p.ne',inv_split _ _ _ p l,mul_neg,mul_add]
  refine Same.neg (.add ?_ ?_)
  · exact ((Same.lit (2*r)).mul (g i le_rfl)).cast (by push_cast;ring1)
  rw [mid,mul_sum]
  apply Same.total (g:=fun j=>4*gain R i*part r a f i j)
  intro j m t
  have lt : j<i:=by omega
  have ne : (i:R)≠0:=Nat.cast_ne_zero.mpr p.ne'
  refine (((Same.lit (2*(2*(i-j)+r*j)*pairs i j)).mul
    (g j (by omega))).mul (k (i-j) (by omega))).cast ?_
  rw [part,full,ite_eq_right (by omega),←gain_prod m lt]
  push_cast
  field_simp
  ring1

lemma drift_at (q : Model R) (p : 0<i) : Same q false (fun _=>drift i) (4*drag R i) := by
  apply Same.const
  by_cases t : i=1
  · rw [t]
    simp [drift,drag]
  have h : 4≤2*i*(i-1):=by
    have d : 1≤i-1:=by omega
    exact (show 4≤2*i by omega).trans (Nat.le_mul_of_pos_right _ d)
  rw [drift,ite_eq_right t,Pack.read_neg,Pack.read_lit,Nat.cast_sub h,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_sub (by omega : 1≤i)]
  unfold drag
  push_cast
  ring1

lemma Match.kick {v : Fin 6 → Pack} {s : Series R}
    (g : Match q b (gain R) x a i) (p : 0<i)
    (h : Same q b v (4*gain R i * f i))
    (e : s (i+1)=LineScale.kick a f i) :
    Same q b (fun j=>drift i*x j i + v j) (gain R (i+1)*s (i+1)) := by
  rw [e,gain_kick _ _ p]
  exact ((drift_at q p).mul (g i le_rfl)).add h

end

end LineScale
