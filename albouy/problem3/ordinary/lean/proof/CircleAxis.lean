import CircleTurn

/-! Only the normal component of a rigid rotation contributes to its in-plane change of shape. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}
variable {n o p : V E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma double_rotor (q : Sphere.Flat n X) :
    rotor n (rotor n X)= (-(n ⋆₃ n)) • X := by
  have k (x : V E) (h : n ⋆₃ x=0) : n ×₃ (n ×₃ x)= (-(n ⋆₃ n)) • x := by
    rw [double_cross,h,zero_smul,zero_sub,neg_smul]
  funext i
  rcases i with j|j
  · exact congrFun (k _ q.1) j
  exact congrFun (k _ q.2) j

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma spin_normal (m : Data) (g : ℝ →+* E) (q : Sphere.Flat n Q) (o : V E) :
    n ⋆₃ Sphere.spin m g Q (rotor o Q)=Oval.weight m g Q Q*(o ⋆₃ n) := by
  rw [←rotation_work,Oval.sym,rotation_work,rotorSpin _ _ q,dot_mul]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma rotor_change (d : Law D) (o : V E) (Q : Idx → E) :
    D ∘ rotor o Q=rotor (D ∘ o) Q+rotor o (D ∘ Q) := by
  funext i
  rcases i with j|j
  · exact congrFun (dif_cross d o (Ruler.x Q)) j
  exact congrFun (dif_cross d o (Ruler.y Q)) j

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma rotor_rate (l : n ⋆₃ n≠0) (q : Sphere.Flat n Q) (p : Sphere.Flat n X)
    (o : V E) :
    rates Q (rotor o X)=((o ⋆₃ n)/(n ⋆₃ n)) • rates Q (rotor n X) := by
  rw [←rates_scale]
  apply (rates_equal _ _ _).mpr
  intro i
  have k : n ×₃ (B i X ×₃ B i Q)=0 := by
    rw [double_cross,q.side,p.side,zero_smul,zero_smul,sub_zero]
  obtain ⟨a,j⟩ := Symmetry.Gram.Coordinates.proportional k l
  rw [show B i (((o ⋆₃ n)/(n ⋆₃ n)) • rotor n X)=((o ⋆₃ n)/(n ⋆₃ n)) • B i (rotor n X)
        from Axial.scale _ i false _,rotor_edge,rotor_edge,dot_mul,
      dot_comm (B i Q),dot_comm (B i Q),←dot_cycle,←dot_cycle,j,dot_mul,dot_mul]
  rw [←mul_assoc, mul_right_comm,div_mul_cancel₀ _ l,mul_comm]

end
end Three.Circle
