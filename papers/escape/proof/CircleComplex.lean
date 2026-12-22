import CircleOrientation

/-! When rotation through the triangle plane is present, an allowed displacement gives a second one by a projected quarter-turn. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}
variable (v : Motion m g Q U A F Z)
include v


lemma moving_center (q : narrow m g Q) (e : Split m g Q U R H) (y : allowed m g Q Y) :
    ∃ D, Delta g D ∧ D ∘ Q=Y ∧ Moves g Q (D ∘ R) := by
  obtain ⟨a,b,t⟩ := pair v.triangle q v.zero v.zero_second v.tangent v.second
    v.active v.independent y.2 y.1
  let K := bracket Z F
  have d := v.vertical.br v.flow
  have s : bracket Z K ∘ Q=Z ∘ (Z ∘ U) := by
    rw [vec,show K ∘ Q=Z ∘ U from v.direction,v.fixed,zeroV d.law,sub_zero]
  refine ⟨_,Three.Dilation.plus (d.scale a) ((v.vertical.br d).scale b),?_,
    ((center_change v q e).scale a).add ((center_second v q e).scale b)⟩
  rw [t,←s,←v.direction]
  rfl

theorem quarter (q : narrow m g Q) (c : constrained g Q) (l : across m g Q U)
    (y : allowed m g Q Y) (d : Oval.weight m g Q (Y-t • Q)=0) :
    allowed m g Q (rotor (pole Q) (Y-t • Q)) := by
  obtain ⟨R,H,e⟩ := split v q
  obtain ⟨o,i⟩ := rotate v.triangle (no_work v c e)
  obtain ⟨J,h,k,a⟩ := moving_center v q e y
  rw [i] at a
  obtain ⟨X,u,w⟩ := tangency h k (plane_of_spin v.triangle y.2) a
    (Umbilic.pos v.triangle).ne' (axis_component e i l)
  have z : Sphere.spin m g Q (rotor (pole Q) (Y-t • Q))=0 := by
    rw [spin_rotor m g (in_plane Q),d,zero_smul]
  refine ⟨promote v c u z ?_,z⟩
  have j : rotor (pole Q) (Y-t • Q)=rotor (pole Q) Y-t • rotor (pole Q) Q := by
    have r (x y : V E) :
        pole Q ×₃ (x-t • y)=pole Q ×₃ x-t • (pole Q ×₃ y) := by
      rw [cross_diff,cross_scaled]
    funext i
    rcases i with d|d
    · exact congrFun (r (Ruler.x Y) (Ruler.x Q)) d
    exact congrFun (r (Ruler.y Y) (Ruler.y Q)) d
  rw [w,j,rates_sub,rates_scale,frozen,smul_zero,sub_zero]

end
end Three.Circle
