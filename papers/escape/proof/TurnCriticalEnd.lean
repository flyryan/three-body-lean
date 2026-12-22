import TurnCriticalExact

/-! Regular errors near a critical pole disappear in the residue. -/
namespace Three.TurnCritical
noncomputable section
open LogPole LinePole IsoResidue
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {D Z : E → E}
  {u A H U L P Q B x y w : E} {N : ℕ} {c : ℕ → E}


structure End (S : Subring E) (u A H U : E) (D Z : E → E) : Prop
    extends IsoResidue.Branch S u A H D Z where
  shift : A*H-U ∈ S
  correction : H+Z H ∈ S
  correctionU : U+Z U ∈ S

variable (m : End S u A H U D Z)
include m

omit [CharZero E] in
theorem End.weight : D A*U∈S := by
  have i:=S.sub_mem (S.mul_mem m.ori m.critical) (S.mul_mem (m.stableD _ m.ori) m.shift)
  convert i using 1
  ring

theorem End.calculate (d : Law D) (b : B∈S) (l : L∈S) (w : P=L+(N:E)*U)
    (q : D Q =
      2*(U*(3*B+(N:E)*(D A*H)) - (H+Z H)*(D A*P) -
         (D A*H)*(Z L+(N:E)*(Z U+U)))) :
    H*(3*B+(N:E)*(D A*H)) ∈ S := by
  let X := 3*B+(N:E)*(D A*H)
  have v : X∈S := S.add_mem (S.mul_mem (by simp) b) (S.mul_mem (nat_mem S N) m.critical)
  have r : D A*P∈S := by
    rw [w,mul_add,mul_left_comm (D A) (N:E)]
    exact S.add_mem (S.mul_mem (m.stableD _ m.ori) l) (S.mul_mem (nat_mem S N) m.weight)
  have e := S.mul_mem m.correction r
  have f := S.mul_mem m.critical (S.add_mem (m.stableZ _ l) (S.mul_mem
    (nat_mem S N) ((add_comm U (Z U)) ▸ m.correctionU : Z U+U∈S)))
  have k : u*U∈S := by
    convert S.sub_mem (S.mul_mem m.ori m.pole.value) (S.mul_mem m.reg m.shift) using 1
    ring
  have z : u*D Q ∈ S := by
    rw [q,mul_left_comm u 2,mul_sub u,mul_sub u,←mul_assoc u U]
    exact S.mul_mem (by simp) (S.sub_mem (S.sub_mem (S.mul_mem k v)
      (S.mul_mem m.reg e)) (S.mul_mem m.reg f))
  have g := m.stableD Q (recover m.toLocal d m.stableD m.step z)
  have half : (2:E)⁻¹∈S := by simpa only [Nat.cast_one,one_add_one_eq_two] using m.ints 1
  have y : U*X∈S := by
    have j := S.add_mem (S.add_mem (S.mul_mem half g) f) e
    rw [q,←mul_assoc,inv_mul_cancel₀ (by norm_num : (2:E)≠0),one_mul] at j
    convert j using 1
    dsimp only [X]
    ring
  change H*X∈S
  have j := S.mul_mem m.invA (S.add_mem y (S.mul_mem m.shift v))
  rw [show U*X+(A*H-U)*X=A*(H*X) by ring,inv_mul_cancel_left₀ m.neA] at j
  exact j

end
end Three.TurnCritical
