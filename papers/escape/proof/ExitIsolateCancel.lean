import ExitIsolateTransport

/-! A primitive of a combination gives a primitive of its three pair terms. -/
namespace Three.ExitIsolate
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits ExitTable ExitEven
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  {P : Diagram} {X Y : Test ℝ}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
  {A B : K}


theorem remove (p : ExitGauge.Frame R i D s) (q : Roots (i.comp k) s r P.pos P.heights)
    (o : isolated l P.pos) (h : same P.pos P.heights r)
    (v : regular P X) (w : regular P Y)
    (u : made D (blend P k i s X Y A B l e f r)) :
    made D (P.pairs k i s r (join k X Y A B) l e f) := by
  have pa (σ : E ≃ₐ[R] E) := carry P k X Y A B l e f r σ.toRingHom
    (fixes p σ).1 (fixes p σ).2
  have t:=ExitSheet.even p q o h (F:=blend P k i s X Y A B l e f) pa u
  let d:=A*k (constant P X l e f)+B*k (constant P Y l e f)
  have a : blend P k i s X Y A B l e f r+blend P k i s X Y A B l e f (-r)=
      2*(i d+P.pairs k i s r (join k X Y A B) l e f) := by
    rw [total_line]
    simp only [d,map_add,map_mul,blend]
    linear_combination i A*(ExitEven.all q v l e f)+i B*(ExitEven.all q w l e f)
  rw [a] at t
  have two : D 2=0 := by simpa only [map_ofNat] using p.fix 2
  have y:=t.cancel p.law two (by norm_num)
  simpa only [add_sub_cancel_right,add_sub_cancel_left] using
    y.sub p.law (made.base p.law p.step (p.fix d))

theorem change (p : ExitGauge.Frame R i D s) (q : Roots (i.comp k) s r P.pos P.heights)
    (o : isolated l P.pos) (h : same P.pos P.heights r)
    (v : regular P X) (w : regular P Y)
    (u : made D (blend P k i s X Y A B l e f r)) (m : Edge)
    (d : ExitSheet.separate m P.pos P.heights) :
    made D (P.pairs k i s (ExitSheet.flip m r) (join k X Y A B) l e f) := by
  obtain ⟨j,t,g⟩:=p.base
  obtain ⟨σ,y⟩:=ExitSheet.single g t q d
  obtain ⟨b,a⟩:=fixes p σ
  obtain ⟨q',h'⟩:=ExitFour.push σ.toRingHom b a rfl q h
  rw [←y]
  apply remove p q' o h' v w
  rw [←carry P k X Y A B l e f r σ.toRingHom b a]
  exact u.move g t p.law p.step p.fix σ

end
end Three.ExitIsolate
