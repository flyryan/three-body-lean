import LockEnergy

namespace Three.Locked
noncomputable section
open Filter Topology RealPhase ExitWave ExitPlane ExitLine ImpulseGeometry ImpulseSieve
  ExitColumn ExitKernel ExitAngle OpenImpulse
variable {v b q q' Y : Point} {m : Data} {g δ s t : ℝ} {x y z : V ℝ}

/-! Both reflections preserve scalar products. The reflected position
also interchanges the two short labels, leaving the third label fixed. -/

structure Reflect (v : Point) where
  ρ : V ℝ →ₗ[ℝ] V ℝ
  dot : ∀ x y,ρ x ⋆₃ ρ y=x ⋆₃ y
  one : ρ (edgeAt v .y)=edgeAt v .x
  two : ρ (edgeAt v .x)=edgeAt v .y

namespace Reflect
variable (J : Reflect v)

def turn (q : Point) := weld (J.ρ (edgeAt q .y)) (J.ρ (edgeAt q .x))

lemma fst (q : Point) : edgeAt (J.turn q) .x=J.ρ (edgeAt q .y) := weld_x _ _
lemma snd (q : Point) : edgeAt (J.turn q) .y=J.ρ (edgeAt q .x) := weld_y _ _
lemma sum (q : Point) : edgeAt (J.turn q) .z=J.ρ (edgeAt q .z) := by
  rw [at_z,J.fst,J.snd,at_z q,map_add,add_comm]
lemma third : J.ρ (edgeAt v .z)=edgeAt v .z := by
  rw [at_z,map_add,J.one,J.two,add_comm]

lemma move (q b : Point) (t : ℝ) :
    J.turn (q+t • b)=J.turn q+t • J.turn b := by
  apply edge_ext <;> simp only [PathForce.edge_add,PathForce.edge_smul,J.fst,J.snd,map_add,map_smul]

lemma center_eq {i j : Edge} (w : J.ρ (edgeAt v j)=edgeAt v i)
    (z : edgeAt q' i=J.ρ (edgeAt q j)) : center v q' i=center v q j := by
  rw [center,center,cov,cov,speed,speed,norm2,norm2,←w,z,J.dot,J.dot]

lemma piece_eq {i j : Edge} (w : J.ρ (edgeAt v j)=edgeAt v i)
    (z : edgeAt q' i=J.ρ (edgeAt q j)) : piece v q' i=J.ρ (piece v q j) := by
  have h : size v q' i=size v q j := by
    rw [size,size,RealPhase.dist,RealPhase.dist,RealPhase.dist,RealPhase.dist,←w,z,J.dot,J.dot]
  unfold piece OpenImpulse.factor
  rw [impact_apply,impact_apply,J.center_eq w z,h,z,←w,map_add,map_smul,map_smul,map_sub,map_smul]

lemma ahead (e : Ahead v q) : Ahead v (J.turn q) := by
  intro i
  cases i
  · rw [J.center_eq J.one (J.fst q)];exact e .y
  · rw [J.center_eq J.two (J.snd q)];exact e .x
  · rw [J.center_eq J.third (J.sum q)];exact e .z

lemma invariant (m : Data) (g : ℝ) (q : Point) :
    energy m v g (J.turn q)=energy m v g q := by
  simp only [energy,massForm,J.piece_eq J.one (J.fst q),
    J.piece_eq J.two (J.snd q),J.piece_eq J.third (J.sum q),
    add_dot,J.dot,dot_comm (piece v q .y) (piece v q .x)]
  ring

lemma test (R : Axes v) (m : Data) :
    J.turn (R.test m)= - R.test m := by
  have negEdge (x : Point) (i : Edge) : edgeAt (-x) i= -edgeAt x i := map_neg (component i) x
  apply edge_ext <;>
    simp only [J.fst,J.snd,negEdge,R.testX,R.testY,map_add,map_neg,map_smul,
      J.one,J.two,J.third,neg_neg]

lemma odd (R : Axes v) (eq : m.m₁=m.m₃) (e : Ahead v q) (g : ℝ) :
    response m v g (J.turn q)= -response m v g q := by
  have a:=R.direction eq (J.ahead e) g
  have b:=R.direction eq e g
  have c : HasDerivAt (fun t:ℝ=>energy m v g (J.turn q+t • R.test m))
      (-response m v g q) 0 := by
    have h : HasDerivAt (fun t:ℝ=> -t) (-1) 0 := (hasDerivAt_id' _).neg
    have j:=b.scomp_of_eq 0 h (neg_zero)
    have w : (fun t:ℝ=>energy m v g (J.turn q+t • R.test m)) =
        (fun t:ℝ=>energy m v g (q+(-t) • R.test m)) := by
      funext t
      rw [←J.invariant m g (q+(-t) • R.test m),J.move,J.test R,smul_neg,neg_smul,neg_neg]
    rw [w]
    simpa only [Function.comp_def,smul_eq_mul,mul_neg_one,neg_one_mul] using j
  exact a.unique c

lemma project (R : Axes v) (eq : m.m₁=m.m₃) (e : Ahead v q)
    (j : J.turn q=q) (g : ℝ) (b : Point) :
    responseD m v g q (J.turn b)= -responseD m v g q b := by
  have a:=measure R.window.apart e m g (J.turn b)
  have c:=(measure R.window.apart e m g b).neg
  have u : ∀ᶠ t:ℝ in 𝓝 0,Ahead v (q+t • b) :=
    (move_rate q b).continuousAt.eventually (by simpa using OpenRegular.stable e)
  apply a.unique
  apply c.congr_of_eventuallyEq
  filter_upwards [u] with t h
  rw [Pi.neg_apply, ←J.odd R eq h g,J.move,j]

end Reflect

end
end Three.Locked
