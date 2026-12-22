import IsoEndsFinal

/-! Integer readings are unique and commute with finite averages. -/
namespace Three.IsoMean
noncomputable section
open LineValue LineTame IsoRead IsoEnds LineAverage LinePolynomial LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n d : ℕ}
  {P Q : LineValue.Point K E} {G H : E → E}
  {R z x : E} {e l A B C D X Y : K}
  {F : Fin (n+1) → E} {i : K →+* E} {j : FieldOf K →+* E}


theorem unique (u : Data P H z) (p : Digit P H z x d A) (q : Digit P H z x d B) :
    A=B := by
  have k := LineWall.Silent.sub u.law p q
  rw [sub_sub_sub_cancel_left] at k
  exact (sub_eq_zero.mp (k.read u.site ((P.const B).sub (P.const A)))).symm

theorem digits (u : Data P H z) {L : Fin (n+1) → K}
    (v : ∀ t, Digit P H z (F t) d (L t)) :
    Digit P H z (avg F) d (avg L) := by
  have r := LineWall.Silent.sum u.law Finset.univ
    (f:=fun t => F t/z^d-P.i (L t)) v
  have k := IsoRead.scale u ((n:K)+1)⁻¹ r
  rw [map_inv₀,map_add,map_one,map_natCast,Finset.sum_sub_distrib,←Finset.sum_div,←map_sum] at k
  unfold Digit
  rw [avg,avg,map_div₀,map_add,map_one,map_natCast]
  convert k using 1
  ring

theorem one_digit (u : Data P H z) (w : Value P ((x-P.i l)/z) X) :
    Digit P H z x 1 X := by
  have r := w.sub (P.const X)
  rw [sub_self] at r
  have k := (LineWall.Silent.pure u.law r).add u.law (u.site.low 1 0 (by decide) l)
  unfold Digit
  convert k using 1
  ring

end
end Three.IsoMean
