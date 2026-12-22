import TurnCriticalEnd

/-! The first two coefficient equations force second-order divisibility. -/
namespace Three.TurnCritical
noncomputable section
open LogPole LinePole IsoResidue
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {D Z : E → E}
  {u A H U L P Q B x y w : E} {N : ℕ} {c : ℕ → E}


variable (m : End S u A H U D Z)
include m

omit [CharZero E] in
theorem End.cross (d : Law D) (z : Law Z) (i : Z u=0) :
    Crossing S u D (IsoResidue.along D Z A) := by
  have r : IsoResidue.along D Z A u= - A := by
    rw [IsoResidue.along,i,m.step,mul_zero,mul_one,zero_sub]
  exact ⟨m.toLocal,d,IsoResidue.law d z,m.stableD,IsoResidue.stable m.stableD m.stableZ m.ori,
    m.step,by rw [r];exact neg_ne_zero.mpr m.neA,
    by rw [r,inv_neg];exact S.neg_mem m.invA⟩

theorem End.bound (d : Law D) (z : Law Z) (i : Z u=0)
    (a : IsoResidue.along D Z A H = -D U)
    (r : Recurrence D (IsoResidue.along D Z A) H N c) (n : 0<N) :
    H^2*(3*last D Z A N c+(N:E)*D A)∈S := by
  let B:=H*last D Z A N c
  let L:=H*c 1-(N:E)*U
  have l : D L=B:=first d z m.pole.ne a r
  have c₀:B∈S:=LinePole.remove (m.cross d z i) m.pole r l
  have c₁:L∈S:=recover m.toLocal d m.stableD m.step
    (by rw [l];exact S.mul_mem m.reg c₀)
  have q : D (H^2*c 2)=(B+((N:E)-2)*D U)*(H*c 1)-
      H*IsoResidue.along D Z A (H*c 1) := by
    rw [LinePole.second d (IsoResidue.law d z) m.pole.ne r n,a]
    dsimp only [B,cofactor,last]
    ring
  have w : H*c 1=L+(N:E)*U:=by dsimp only [L];ring
  have o:=m.calculate d c₀ c₁ w (second d z a w l q)
  convert o using 1
  dsimp only [B]
  ring

end
end Three.TurnCritical
