import FibreForce

/-! The physical equations satisfy the planar orbit hypotheses. -/
namespace Three.RealPhase.Fibre
noncomputable section
variable {E : Type} [Field E] [CharZero E] {g : Mix E} {A : Axes E} {m : Data}
  {φ : Phase →+* E} {h : ℝ} {F : E → E}

namespace Readout
variable (r : Readout m h φ F A g)
include r

lemma du : F (F (g.site A m h φ).x)= -(g.site A m h φ).fx := by
  have p : A.plus (speed₁ φ)=g.a*F (g.site A m h φ).x := by
    rw [r.dx,Axes.plus,Axes.plus,←A.comp_scale,g.left]
  have t := congrArg F p
  rw [r.frame.dplus r.law,r.force₁,prodD r.law,(r.constant r.real).a,zero_mul,
    zero_add,←mul_neg] at t
  exact mul_left_cancel₀ g.na t.symm

lemma dv : F (F (g.site A m h φ).r)= -(g.site A m h φ).fr := by
  have p : A.plus (speed₂ φ)=g.c*F (g.site A m h φ).x+g.b*F (g.site A m h φ).r := by
    rw [r.dx,r.dr,Axes.plus,Axes.plus,Axes.plus,←A.comp_scale,←A.comp_scale,←A.comp_add,g.right]
  have t := congrArg F p
  rw [r.frame.dplus r.law,r.force₂,r.law.add,prodD r.law,prodD r.law,
    (r.constant r.real).c,(r.constant r.real).b,r.du] at t
  apply mul_left_cancel₀ g.nb
  linear_combination -t

theorem motion : Motion (g.site A m h φ) (A.base (scalar φ)) F :=
  ⟨r.law,(A.base_fixed r.law).mpr ⟨r.real,r.frame⟩,r.du,r.dv,r.angle_eq,r.energy_eq⟩

theorem bounds (w : Horizontal (RingHom.ker φ)) :
    (RingHom.ker φ).height ≤ 4 ∨ 6 ≤ (RingHom.ker φ).height :=
  ambient w (r.toFits.parametric h r.toAligned w) r.motion
    (fun _ => r.toFits.position h r.toAligned) r.velocities
end Readout

theorem Orbit.bounds [IsAlgClosed E] (o : Orbit m h φ F)
    (w : Horizontal (RingHom.ker φ)) :
    (RingHom.ker φ).height ≤ 4 ∨ 6 ≤ (RingHom.ker φ).height := by
  obtain ⟨A,s⟩ := align (gram w)
  obtain ⟨g,k⟩ := Mix.factor m (scalar φ)
  exact Readout.bounds ⟨o,k,s⟩ w

end
end Three.RealPhase.Fibre
