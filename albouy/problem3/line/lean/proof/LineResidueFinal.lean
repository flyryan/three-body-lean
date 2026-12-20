import LineResidueTransverse

/-! A residue equation for every positive degree, including degree one -/
namespace Three.LineResidue
noncomputable section
open ZPlane LinePole LineField LogPole
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {D Z : E → E} {a u v r h p H P Q L n x y : E} {N : ℕ} {c : ℕ → E}


omit [CharZero E] in
lemma integer (S : Subring E) (i : ℕ) : (i:E) ∈ S := by
  induction i with
  | zero => rw [Nat.cast_zero]; exact S.zero_mem
  | succ i ih => rw [Nat.cast_succ]; exact S.add_mem ih S.one_mem

theorem obstruction (w : Crossing S u D Z) (v : Simple S u H)
    (q : Recurrence D Z H N c) (o : 0 < N)
    (au : Z u = -a) (aa : D a = 0) (za : Z a = 0) (ma : a ∈ S)
    (ar : D r = 0) (zr : Z r = 0) (mr : r ∈ S) (ir : r⁻¹ ∈ S) (er : r ≠ 0)
    (mh : h ∈ S) (mp : p ∈ S) (ml : L ∈ S)
    (b : H = r*u⁻¹+h) (f : H*c 1 = (N:E)*a*r*u⁻¹+p) (e : cofactor Z H N c = L) :
    Multiple S u (2*a*L - Z p - (N:E)*a^2*D h) := by
  have j := first w.dx w.dy v.ne q
  have k := second w.dx w.dy v.ne q o
  rw [e] at j k
  have dv : D u⁻¹ = -(u⁻¹)^2 := by rw [inv w.dx w.ne,w.du];ring
  have zv : Z u⁻¹ = a*(u⁻¹)^2 := by rw [inv w.dy w.ne,au,neg_neg]
  have eq := eliminate w.dx w.dy aa ar (number w.dx N) za zr (number w.dy N) dv zv b f j k
  have two : (2:E) ∈ S := by simpa only [Nat.cast_ofNat] using integer S 2
  refine cancel (vanishes w ?_ ?_ eq) er ir
  · exact S.sub_mem (S.mul_mem (S.mul_mem two (w.sy _ mh)) mp)
      (S.mul_mem mh (w.sy _ mp))
  · exact S.mul_mem mr (S.sub_mem (S.sub_mem (S.mul_mem (S.mul_mem two ma) ml)
      (w.sy _ mp)) (S.mul_mem (S.mul_mem (integer S N) (S.pow_mem ma 2)) (w.sx _ mh)))

end
end Three.LineResidue
