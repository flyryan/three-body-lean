import TorquePhysical

/-! The hypotheses at the generic point follow from a preserved family in the fixed plane. -/
namespace Three.Torque
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre


theorem realize (w : Ruler.At m h ℓ S φ) (v : m.Persists S)
    (n : ∃ r∈S, area r≠0) (p : ∀ i, 0<φ (rootVar i)) (l : ℓ≠0)
    (b : ¬m.isosceles S) (t : ¬algebraicRates S)
    (d : 3≤(positionEquations S).height)
    (h₁ : ∀ r∈S, Frame.inPlane ℓ r) :
    ∃ F Z, Round.Sheet m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)
      (φ ∘ (m.derivative ∘ velocity)) F Z ((φ.comp sc) ∘ ℓ) := by
  obtain ⟨F,Z,j⟩ := Dilation.actual w v n t p
  have z : narrow m (φ.comp sc) (φ ∘ position) := by
    intro u
    have a := Dilation.total w u
    obtain ⟨r,k,q⟩ := n
    have i := Freedom.four a (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b) q (fun _ e => e r k)
    exact (by norm_num : ¬(3:ℕ∞)≤2) (d.trans i)
  have k (x : V ℝ) (a : x≠0) : (φ.comp sc) ∘ x≠0 := by
    intro e
    exact a (funext fun i => (map_eq_zero_iff _ (φ.comp sc).injective).mp (congrFun e i))
  refine ⟨F,Z,j,Sphere.genericPlane w (e:=ℓ) (fun r y => (Sphere.inPlane.mp (h₁ r y)).1),
    k _ l,fun {_} e => funext fun _ => e.fixed _,?_,?_⟩
  · have y : Sphere.spin m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)=
        (φ.comp sc) ∘ (m.mass • ℓ) := w.value
    rw [y]
    exact k _ (smul_ne_zero m.mass_pos.ne' l)
  exact fun u => b (lift_symmetry w v (j.symmetric z u (read_newton w n p) (matrix_force m _)))

end
end Three.Torque
