import ShearScaleFinal

/-! Splitting a two-term radical expression over a subfield. -/
namespace Three.ForceSplit
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime _root_.Three.ShearScale SquareClasses
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E} {c₁ c₂ u₁ u₂ : E} {i : Edge} {c : ℝ}


lemma cancel {a b : E} (i : a∈K) (n : a≠0) (u : a*b∈K) : b∈K := by
  have v := K.div_mem u i
  rwa [mul_div_cancel_left₀ _ n] at v

lemma split [CharZero E] (a : c₁∈K) (b : c₂∈K) (x : u₁*u₁∈K) (y : u₂*u₂∈K)
    (s : c₁*u₁+c₂*u₂∈K) (p : ¬Sq K.toSubring (u₁*u₁*(u₂*u₂))) :
    c₁=0 ∨ c₂=0 := by
  by_contra! j
  have w : (c₁*u₁+c₂*u₂)*(c₁*u₁+c₂*u₂)-c₁*c₁*(u₁*u₁)-c₂*c₂*(u₂*u₂)=
      2*(c₁*c₂)*(u₁*u₂) := by ring
  have t := K.sub_mem (K.sub_mem (K.mul_mem s s) (K.mul_mem (K.mul_mem a a) x))
    (K.mul_mem (K.mul_mem b b) y)
  rw [w] at t
  have z : (2:E)∈K := by rw [←one_add_one_eq_two];exact K.add_mem K.one_mem K.one_mem
  exact p ⟨_,cancel (K.mul_mem z (K.mul_mem a b))
    (mul_ne_zero two_ne_zero (mul_ne_zero j.1 j.2)) t,by ring⟩

lemma both (a : c₁∈K) (b : c₂∈K) (x : ¬Sq K.toSubring (u₁*u₁))
    (y : ¬Sq K.toSubring (u₂*u₂)) (s : c₁*u₁+c₂*u₂∈K) (j : c₁=0 ∨ c₂=0) :
    c₁=0 ∧ c₂=0 := by
  rcases j with e|e
  · rw [e,zero_mul,zero_add] at s
    exact ⟨e,Classical.byContradiction fun d => y ⟨u₂,cancel b d s,rfl⟩⟩
  rw [e,zero_mul,add_zero] at s
  exact ⟨Classical.byContradiction fun d => x ⟨u₁,cancel a d s,rfl⟩,e⟩

end
end Three.ForceSplit
