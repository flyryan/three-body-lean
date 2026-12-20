import SpinReadAngular

/-! Height obstruction under in-plane position freedom. -/
namespace Three.SpinRead
noncomputable section
open RealPhase RealPhase.Fibre RealPhase.Data ZPlane
variable {E : Type} [Field E] [CharZero E] {g : Mix E} {A : Axes E} {m : Data}
  {φ : Phase →+* E} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {F : E → E}


def Varies (A : Axes E) (φ : Phase →+* E) :=
  ∀ x y : V E, A.n ⋆₃ x=0 → A.n ⋆₃ y=0 →
    ∃ Z : E → E, Law Z ∧ (∀ r, Z (scalar φ r)=0) ∧ Z ∘ first φ=x ∧ Z ∘ second φ=y

section
variable (h : ℝ) (k : g.Fits m (scalar φ)) (s : Aligned A (first φ) (second φ))
include k s

theorem parametric (w : Varies A φ) :
    Parametric (g.site A m h φ) (A.base (scalar φ)) := by
  refine ⟨k.shape h s,k.constants h,g.site_nr _ _ _ _,?_⟩
  intro a b c d
  let u := A.lift a c
  let v := A.lift b d
  obtain ⟨D,l,t,x,y⟩ := w (g.a • u) (g.c • u+g.b • v)
    (by rw [dot_mul,A.n_lift,mul_zero])
    (by rw [dot_add,dot_mul,dot_mul,A.n_lift,A.n_lift,mul_zero,mul_zero,zero_add])
  have e := s.fixed l (by rw [x,dot_mul,A.n_lift,mul_zero])
    (by rw [y,dot_add,dot_mul,dot_mul,A.n_lift,A.n_lift,mul_zero,mul_zero,zero_add])
  obtain ⟨r,q⟩ := (k.constant t).differentiate l (first φ) (second φ)
  have i := g.undo x y
  have j := r.trans i.1
  have o := q.trans i.2
  refine ⟨D,l,(A.base_fixed l).mpr ⟨t,e⟩,?_,?_,?_,?_⟩
  · simp only [Mix.site];rw [e.dplus l,j];exact (A.project a c).1
  · simp only [Mix.site];rw [e.dplus l,o];exact (A.project b d).1
  · simp only [Mix.site];rw [e.dminus l,j];exact (A.project a c).2
  · simp only [Mix.site];rw [e.dminus l,o];exact (A.project b d).2

end

namespace Record
variable (r : Record m h ℓ S φ F A g)
include r

theorem motion : AngularGap.Planar (g.site A m h φ) (A.base (scalar φ)) F :=
  ⟨r.law,(A.base_fixed r.law).mpr ⟨r.real,r.frame⟩,r.du,r.dv,r.spin,r.energy_eq⟩

theorem exclude (w : Varies A φ) (p : (cartEquations S).IsPrime) :
    (cartEquations S).height≠(positionEquations S).height+5 :=
  RateBridge.exclude r.toAt p r.motion (parametric h r.toFits r.toAligned w)
    (fun _ z => r.toFits.position h r.toAligned z) r.velocities

end Record

end
end Three.SpinRead
