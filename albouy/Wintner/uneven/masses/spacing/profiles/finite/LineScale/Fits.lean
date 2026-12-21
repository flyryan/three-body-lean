module

public import LineScale.Model

@[expose] public section
namespace LineScale
noncomputable section
open LineDigits Finset
variable {R : Type} [Field R] [CharZero R]


abbrev Family := Fin 6 → LineDigits.Seq
def Match (q : Model R) (b : Bool) (g : Series R) (x : Family) (a : Series R) (n : ℕ) :=
  ∀ i, i≤n → Same q b (fun j=>x j i) (g i*a i)

abbrev Fits (q : Model R) (b : Bool) := Match q b (gain R)
abbrev Large (q : Model R) (b : Bool) := Match q b (full R)

inductive Side : Bool → Bool → Bool → Prop
  | left (b : Bool) : Side false b b
  | right (b : Bool) : Side b false b

variable {q : Model R} {b c d : Bool} {a g f : Series R}
  {x y : Family} {z : Fin 6 → Pack} {n i : ℕ}
omit [CharZero R]

lemma Side.mult {u v : Fin 6 → Pack} {r s : R} (w : Side b c d)
    (p : Same q b u r) (h : Same q c v s) : Same q d (fun j=>u j * v j) (r*s) := by
  cases w with
  | left=>exact p.mul h
  | right=>exact p.times h

lemma Match.cut (h : Match q b g x a n) (m : i≤n) : Match q b g x a i :=
  fun j l=>h j (l.trans m)

lemma Match.next (h : Match q b g x a n)
    (p : Same q b z (g (n+1)*a (n+1))) :
    Match q b g (fun j=>put (x j) (n+1) (z j)) a (n+1) := by
  intro k l
  rcases l.eq_or_lt with rfl|t
  · exact p.congr fun _=>by simp [put]
  exact (h k (by omega)).congr fun _=>by simp [put,t.ne]

lemma Match.put (h : Match q b g x a (i-1)) (u : 0<i)
    (p : Same q b z (g i*a i)) :
    Match q b g (fun j=>LineDigits.put (x j) i (z j)) a i := by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero u.ne'
  exact Match.next (n:=i) h p

lemma Match.base (h : Match q b g x a n) (u : g 0=1) :
    Same q b (fun j=>x j 0) (a 0) := by simpa only [u,one_mul] using h 0 (by omega)

lemma small0 : gain R 0=1 := by rw [gain,factor_zero,Nat.cast_one]
lemma small1 : gain R 1=1 := by rw [gain,factor_one,Nat.cast_one]
lemma large0 : full R 0=1 := by simp [full]

lemma Match.interior (h : Match q b (gain R) x a (i-1))
    (u : Match q c (gain R) y f (i-1)) (v : Side b c d) :
    Same q d (fun l=>LineDigits.interior i (x l) (y l))
      (gain R i * mid i (fun j=>a j*f (i-j))) := by
  rw [mid,mul_sum]
  unfold LineDigits.interior
  apply Same.total (g:=fun j=>gain R i * (a j*f (i-j)))
  intro j p t
  have lt : j<i:=by omega
  refine (v.mult ((Same.lit (4*i*pairs i j)).mul (h j t)) (u (i-j) (by omega))).cast ?_
  push_cast
  rw [←gain_prod p lt]
  ring1

end

end LineScale
