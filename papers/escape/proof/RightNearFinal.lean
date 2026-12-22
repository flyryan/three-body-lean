import RightNearData

/-! The error bound is preserved by units and the logarithmic derivative. -/
namespace Three.RightNear
noncomputable section
open Three RatioLocal 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E}


lemma Near.mul (l : Near G R x a) (r : Near G R y b) : Near G R (x*y) (a*b) := by
  obtain ⟨i,j,w,v⟩:=l.remainder
  obtain ⟨k,p,g,e⟩:=r.remainder
  refine ⟨?_,l.value.mul r.value,_,_,(w.mul r.value).add ((at0.const G l.fixed).mul g),?_⟩
  · rw [prodD G.law,l.fixed,r.fixed,zero_mul,mul_zero,add_zero]
  rw [v,e]
  ring

lemma Near.div [CharZero E] (l : Near G R x a) (r : Near G R y b) (h : b≠0) :
    Near G R (x/y) (a/b) := by
  obtain ⟨i,j,w,v⟩:=l.remainder
  obtain ⟨k,p,g,e⟩:=r.remainder
  have y₀:=r.value.ne h
  have l' := at0.const G l.fixed
  have r' := at0.const G r.fixed
  refine ⟨RightPhysical.divide G.law l.fixed r.fixed h,l.value.div r.value h,
    _,_,((w.mul r').sub (l'.mul g)).div (r.value.mul r') (mul_ne_zero h h),?_⟩
  field_simp
  rw [v,e]
  ring

lemma Near.pow (l : Near G R x a) (k : ℕ) : Near G R (x^k) (a^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero];exact Near.one G R
  | succ k h => rw [pow_succ,pow_succ];exact h.mul l

lemma Near.nat (G : Clock D s) (R : E) (k : ℕ) : Near G R (k:E) (k:E) := by
  induction k with
  | zero => rw [Nat.cast_zero];exact Near.zero G R
  | succ k h => rw [Nat.cast_succ];exact h.add (Near.one G R)

lemma Step.fixed (o : Step G H R) (v : D a=0) : H a=0 := by
  obtain ⟨_,_,e⟩:=o.shift
  rw [e,v,mul_zero]

lemma Step.diff (o : Step G H R) (f : at0 G x a) : at0 G (H x) 0 := by
  obtain ⟨_,u,e⟩:=o.shift
  rw [e]
  simpa only [mul_zero] using u.mul f.diff

theorem Near.diff (l : Near G R x a) (o : Step G H R) : Near G R (H x) 0 := by
  obtain ⟨i,j,w,v⟩:=l.remainder
  obtain ⟨n,z,h⟩:=o.speed
  refine ⟨G.law.zero,o.diff l.value,_,_,((at0.const G z).mul w).add (o.diff w),?_⟩
  rw [v,o.law.add,o.fixed l.fixed,prodD o.law,h]
  ring

end
end Three.RightNear
