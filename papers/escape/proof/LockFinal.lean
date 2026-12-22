import LockSheetRate
import LockGerm

namespace Three.Locked
noncomputable section
open Filter Topology RealPhase ExitWave ExitPlane ExitLine ImpulseGeometry ImpulseSieve
  ExitColumn ExitKernel ExitAngle OpenImpulse
variable {v b q q' Y : Point} {m : Data} {g δ s t : ℝ} {x y z : V ℝ}

/-! The equal-endpoint obstruction uses the full spatial derivative
with the velocity fixed. Only two linear restrictions are concluded. -/

lemma weight_ne (w : OpenBarrier.Window v) (fg : 0<g) (i : Edge) :
    ExitColumn.wt v g i≠0 :=
  mul_ne_zero fg.ne' (pow_ne_zero _ (inv_ne_zero (w.apart i)))

theorem equal {f : ℝ → ℝ} (eq : m.m₁=m.m₃)
    (w : OpenBarrier.Window v) (bal : OpenReading.balance v=0)
    (fg : 0<g) (fd : 0<δ) (p : OpenTest.primitive f)
    (e : ∀ᶠ s in atTop, HasDerivAt (fun t : ℝ =>
      let X := ExitLine.line s v (offset m v δ)+t • b
      SampleWindow.difference v (OpenRegular.field m v g (X,U m v g X))) (f s) 0) :
    SampleWindow.difference v b=0 ∧
    edgeAt v .x ⋆₃ edgeAt b .y=edgeAt v .y ⋆₃ edgeAt b .x := by
  obtain ⟨R⟩:=axes w bal
  let k:=R.width m δ
  let n:=R.origin m δ
  let s (t:ℝ):=(t+n)/k
  have j : k≠0:=R.nz m fd
  let r (t:ℝ):=rho k (s t) 1
  let W:=ExitColumn.wt v g .x
  let Z:=ExitColumn.wt v g .z
  let L:=R.L/k^3
  have d : L≠0:=div_ne_zero R.pos.ne' (pow_ne_zero _ j)
  have t : W≠0:=weight_ne w fg .x
  have u : Z≠0:=weight_ne w fg .z
  have a:=m.h₁
  have c:=m.h₂
  have B : L*ab m.m₁ m.m₂ W≠0 := by unfold ab; positivity
  have C : L*ac m.m₁ m.m₂ W Z≠0 := by
    unfold ac
    exact mul_ne_zero d (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ a.ne')) c.ne') t) u)
  have h : R.along b=0 ∧ R.across b=0 := by
    refine lock (p:=R.along b) (q:=R.across b) (s:=s) (r:=r)
      (A:=L*aa R.h m.m₁ m.m₂ W)
      (Z:=L*az R.h m.m₁ Z (R.along b) (R.across b) (R.firstDual m) (R.secondDual m))
      (n:=n) p j (Eventually.of_forall fun _=>rfl) ?_ R.slope.ne' (R.first_ok m).ne'
      (R.second_ok m) B C ?_
    · exact Eventually.of_forall fun t=>by dsimp only [r]; rw [rho_sq _ _ j,one_pow]
    · filter_upwards [OpenRay.late w.apart (offset m v δ),e] with t hv ht
      have z : ExitLine.line t v (offset m v δ)=R.base (k*s t) k := by
        rw [R.ray eq]
        dsimp only [s]
        rw [mul_div_cancel₀ _ j]
      have b₀ := ht.unique (measure w.apart hv m g b)
      rw [b₀,z]
      rw [z] at hv
      exact R.projected eq g j hv b
  exact R.vanishing b h.1 h.2

#print axioms Three.Locked.equal

end
end Three.Locked
