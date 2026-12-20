import OrbitDenseArc

/-! An equation on a full rotation circle persists under every angular derivative. -/
namespace Three.OrbitDense
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.FullNormal _root_.Three.AxesPlane RealPhase.Fibre RealPhase.Data.Frame MvPolynomial _root_.Three.OrbitTest
variable {m : Data} {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ}
  {p f : R} {Q W : Point} {a b c d k : ℝ}


lemma derivative (Q : Point) (f : R) :
    HasDerivAt (fun t : ℝ => eval (arc Q t) f) (eval Q (OrbitTest.turn f)) 0 := by
  have d : Law OrbitTest.turn := deriv_law _
  have r : eval Q ∘ OrbitTest.direction=direction Q := by
    rw [at_direction,show eval Q ∘ (MvPolynomial.X : Idx → R)=Q from funext eval_X]
    rfl
  have u (i : Idx) : HasDerivAt (fun t : ℝ => eval (arc Q t) (MvPolynomial.X i))
      (direction Q i) 0 := by
    simp only [eval_X]
    exact arc_derivative Q i
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [OrbitTest.turn,derivVec_C,map_zero,eval_C]
    exact hasDerivAt_const _ _
  | add p q y z =>
    simp only [map_add,d.add]
    exact y.fun_add z
  | mul_X p i y =>
    have a : eval Q (OrbitTest.turn (MvPolynomial.X i))=direction Q i := by
      rw [OrbitTest.turn,derivVec_X]
      exact congrFun r i
    simp only [prodD d,map_add,map_mul,a]
    simpa only [at_zero] using y.fun_mul (u i)

set_option maxHeartbeats 800000 in
lemma Vanishes.first (v : Vanishes Q f) : eval Q (OrbitTest.turn f)=0 := by
  have e := derivative Q f
  rw [show (fun t : ℝ => eval (arc Q t) f)=fun _ => 0 from
    funext fun t => v (ca Q t) (sa Q t) (condition Q t)] at e
  exact e.unique (hasDerivAt_const _ _)

lemma Vanishes.next (v : Vanishes Q f) : Vanishes Q (OrbitTest.turn f) :=
  fun _ _ e => (v.all e).first

theorem Vanishes.iterate (v : Vanishes Q f) (n : ℕ) :
    eval Q (OrbitTest.turn^[n] f)=0 := by
  induction n generalizing f with
  | zero => exact start v
  | succ n h => exact h v.next

end
end Three.OrbitDense
