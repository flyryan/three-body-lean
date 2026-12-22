import ExitTwinFinal

/-! Within the repeated quadratic the sign character is rational. -/
namespace Three.ExitDouble
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitQuartic ExitHermite ExitPair
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s X Y : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h u v w c q m x y z : K}


omit [CharZero K] in
lemma live (p : Param i s j) (a : K) : radius (i a) s ≠ 0 := by
  have f : Function.Injective (polyMap j) := j.injective.comp (LineChart.parameter K).inj
  have n:=(map_ne_zero_iff _ f).mpr (Q_ne a 0)
  simpa only [Q,map_add,map_zero,map_pow,add_zero,p.const,p.X,radius] using n

omit [CharZero K] in
lemma belongs (p : Param i s j) (a : K) : radius (i a) s∈j.fieldRange :=
  j.fieldRange.add_mem (j.fieldRange.pow_mem ⟨_,p.var⟩ 2) (j.fieldRange.pow_mem ⟨_,p.base a⟩ 2)

omit [CharZero K] in
lemma diff (d : D s=1) (l : Law D) (f : D X=0) : D (radius X s)=2*s := by
  rw [radius,sq,sq,l.add,prodD l,prodD l,d,f]
  ring

theorem simple_term [IsAlgClosed K] (p : Param i s j) (l : Law D)
    (d : D s=1) (f : ∀ a,D (i a)=0) (n : a≠0)
    (e : integrates j D s (i a) (-(i a)) 0 (i u*radius (i a) s^2)) : u=0 := by
  obtain ⟨r,z,t⟩:=e
  let L:=radius (i a) s
  have y:=live p a
  let B:=r/L
  have g : B∈j.fieldRange:=j.fieldRange.div_mem z (belongs p a)
  have b : B*L=r:=div_mul_cancel₀ _ y
  have h:=congrArg D b
  rw [prodD l,show D L=2*s from diff d l (f a)] at h
  have a₀ : radius (-(i a)) (s+0)=L:=by simp [radius,L]
  rw [size,drift,a₀,add_zero,←h,←b] at t
  apply ExitQuartic.rational p l d f g n
  apply mul_left_cancel₀ (pow_ne_zero 2 y)
  unfold L at *
  unfold radius at *
  linear_combination t

end
end Three.ExitDouble
