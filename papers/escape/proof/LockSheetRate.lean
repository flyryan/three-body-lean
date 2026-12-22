import LockSheet

namespace Three.Locked
noncomputable section
open Filter Topology RealPhase ExitWave ExitPlane ExitLine ImpulseGeometry ImpulseSieve
  ExitColumn ExitKernel ExitAngle OpenImpulse
variable {v b q q' Y : Point} {m : Data} {g δ s t : ℝ} {x y z : V ℝ}

/-! Compare the mixed coefficient from the two normalized coordinates
with the derivative along the original displacement. -/

lemma change_unit {f : ℝ → ℝ} {y : ℝ}
    (a : HasDerivAt f y 0) (k : ℝ) :
    HasDerivAt (fun t:ℝ=>f (t*k)) (k*y) 0 := by
  have h : HasDerivAt (fun t:ℝ=>t*k) k 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const k
  simpa only [Function.comp_def,smul_eq_mul] using a.scomp_of_eq 0 h (zero_mul k).symm

namespace Axes
variable (R : Axes v)

lemma direct (eq : m.m₁=m.m₃) (e : Ahead v q) (g k : ℝ) :
    HasDerivAt (fun a:ℝ=>energy m v g (q+a • (k • R.test m)))
      (k*response m v g q) 0 := by
  simpa only [smul_smul] using change_unit (R.direction eq e g) k

lemma mixed_rate (eq : m.m₁=m.m₃) (g : ℝ) {k z : ℝ}
    (e : Ahead v (R.base (k*z) k)) (b : Point)
    {X D : ℝ} (f : Mixed (fun t a:ℝ =>energy m v g
      (R.place k z (t*R.along b+a*R.firstDual m) (t*R.across b+a*R.secondDual m))) X 0 0 D) :
    D=k^2*responseD m v g (R.base (k*z) k) b := by
  let Y:=R.cut (R.along b) (R.across b)
  let Q:=R.base (k*z) k
  let B:=k • Y
  have p : ∀ᶠ t:ℝ in 𝓝 0,Ahead v (Q+t • B) :=
    (move_rate Q B).continuousAt.eventually (by simpa using OpenRegular.stable e)
  have j : HasDerivAt (fun t:ℝ=>k*response m v g (Q+t • B)) D 0 := by
    apply f.read
    filter_upwards [p] with t h
    simp only [R.motion]
    exact R.direct eq h g k
  have y:=(measure R.window.apart e m g B).const_mul k
  have c:=j.unique y
  unfold B Y at c
  rw [map_smul,smul_eq_mul,R.skew eq e] at c
  rw [c]
  ring

lemma projected (eq : m.m₁=m.m₃) (g : ℝ) {k z : ℝ}
    (n : k≠0) (e : Ahead v (R.base (k*z) k)) (b : Point) :
    let p:=R.along b
    let q:=R.across b
    let u:=R.firstDual m
    let w:=R.secondDual m
    let W:=ExitColumn.wt v g .x
    let Z:=ExitColumn.wt v g .z
    let L:=R.L/k^3
    k*responseD m v g (R.base (k*z) k) b =
    body z (rho k z 1) R.h p q u w
      (L*aa R.h m.m₁ m.m₂ W) (L*ab m.m₁ m.m₂ W)
      (L*ac m.m₁ m.m₂ W Z) (L*az R.h m.m₁ Z p q u w) := by
  dsimp only
  have h : 0<k*(z-R.h) := by rw [mul_sub,mul_comm k R.h];exact R.aheadZ e
  have c (p u : ℝ) : Mixed (fun a b:ℝ=>a*p+b*u) 0 p u 0 := by
    simpa only [zero_add] using Mixed.affine 0 p u
  have f:=c (R.along b) (R.firstDual m)
  have j:=c (R.across b) (R.secondDual m)
  have y:=rho_ne (z:=z) n one_ne_zero
  obtain ⟨M,T⟩:=f.sheet_jet j n rfl y h m.m₁ m.m₂ (ExitColumn.wt v g .x) (ExitColumn.wt v g .z)
  have a:=T.scale (R.L/k^2)
  rw [mul_zero] at a
  have d : ∀ᶠ t:ℝ in 𝓝 0, ∀ᶠ w:ℝ in 𝓝 0,
      1+(t*R.across b+w*R.secondDual m)≠0 ∧
      1+ -(t*R.across b+w*R.secondDual m)≠0 := by
    have h₁ : Continuous (fun t:ℝ=>1+(t*R.across b+0*R.secondDual m)) := by fun_prop
    have h₂ : Continuous (fun t:ℝ=>1+ -(t*R.across b+0*R.secondDual m)) := by fun_prop
    filter_upwards [h₁.continuousAt.eventually_ne (x:=0) (y:=0) (by simp),
      h₂.continuousAt.eventually_ne (x:=0) (y:=0) (by simp)] with t r s
    have i₁ : Continuous (fun w:ℝ=>1+(t*R.across b+w*R.secondDual m)) := by fun_prop
    have i₂ : Continuous (fun w:ℝ=>1+ -(t*R.across b+w*R.secondDual m)) := by fun_prop
    exact (i₁.continuousAt.eventually_ne r).and (i₂.continuousAt.eventually_ne s)
  have u:=R.mixed_rate eq g e b (a.replace (by
    filter_upwards [d] with t w
    filter_upwards [w] with r j
    exact R.scalar m g n j.1 j.2))
  rw [scale_body]
  field_simp at u ⊢
  linear_combination -u

end Axes

end
end Three.Locked
