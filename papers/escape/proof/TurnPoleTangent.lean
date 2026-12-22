import TurnPoleUnit

/-! The coefficient derivatives vanish in every direction fixing the pole and its slope. -/
namespace Three.TurnPole
noncomputable section
open LogPole LinePole
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {u x y H : E}
  {D Y Z : E → E} {N i k : ℕ} {c : ℕ → E}


omit [CharZero E] in
theorem tangent (d : Law Z) (t : Stable S Z) (r : Z u=0) (h : Multiple S u x) :
    Multiple S u (Z x) := by
  obtain ⟨q,j,rfl⟩:=h
  exact ⟨Z q,t q j,by rw [prodD d,r,zero_mul,zero_add]⟩

variable (a : Crossing S u D Y) (v : Pole S u H k) (p : Recurrence D Y H N c)
include a v p

theorem scaled (l : i < N) :
    Multiple S u (((i:E)+1)*k*c (i+1) + (↑((N-i)*k):E)* Y u * c i) := by
  have r : ratio Y (c N)∈S := by
    rw [ratio,div_eq_mul_inv]
    exact S.mul_mem (a.sy _ (regular a v p N le_rfl)) (units a v p N le_rfl).2
  have e : ratio Y (c N)-(↑(0:ℕ):E)*ratio Y u∈S := by simpa using r
  simpa only [zero_add] using leading a v p 0 l e (regular a v p _ l) (regular a v p i l.le)

theorem derivative (d : Law Z) (t : Stable S Z) (r : Z u=0) (s : Z (Y u)=0)
    (i : ℕ) (l : i ≤ N) : Multiple S u (Z (c i)) := by
  induction i with
  | zero =>
    rw [p.initial,d.one]
    exact ⟨0,S.zero_mem,(mul_zero _).symm⟩
  | succ i ih =>
    have w : i<N:=l
    have b:=tangent d t r (scaled a v p w)
    have j:=(ih w.le).times (S.mul_mem (nat_mem S ((N-i)*k)) (a.sy u a.reg))
    let n:=(i+1)*k
    have f : n≠0 := Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos i) v.pos)
    apply Multiple.erase (b:=(n:E)) _ (a.toLocal.inverse_int _ f) (Nat.cast_ne_zero.mpr f)
    simp only [prodD d,d.add,LineField.number d,d.one,s] at b
    convert b.minus j using 1
    dsimp only [n]
    rw [Nat.cast_mul,Nat.cast_succ]
    ring

end
end Three.TurnPole
