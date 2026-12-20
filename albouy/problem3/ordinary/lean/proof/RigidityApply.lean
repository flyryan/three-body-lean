import RigidityNewton

/-! For a force deformation with acceleration in the same two-dimensional span, two side lengths agree. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D : E → E}
  {a b c d u v s t : E} {Q A U W : Idx → E} {f r j : Edge → E}
open Axial Ruler Sphere
variable {i k : Edge}


namespace Newton
variable (w : Newton m g Q r f)
include w

lemma each (d : Delta g D) (p : D ∘ Q=A) (l : D ∘ A=a • Q+b • A)
    (e : D (f i)=s+t*f i) :
    Rate D a b s t (radial (B i Q) (B i A)) (speed (B i Q) (B i A)) (f i) := by
  apply single_edge d.law _ _ (w.length i) (d.fixed m.G) (w.inverse i)
    (w.positive i).ne' (w.live i) e
  · rw [Stretch.diffB d.law,p]
  rw [Stretch.diffB d.law,l]
  exact (Axial.add i false _ _).trans
    (congrArg₂ (·+·) (Axial.scale _ i false _) (Axial.scale _ i false _))

lemma coincidence (d : Delta g D) (p : D ∘ Q=pull m g f Q)
    (l : D ∘ pull m g f Q=a • Q+b • pull m g f Q) :
    f .x=f .y ∨ f .x=f .z ∨ f .y=f .z := by
  obtain ⟨s,t,k⟩ := affine d w.triangle p l
  let A := pull m g f Q
  have z := (w.each d p l (k .x)).triple (w.each d p l (k .y)) (w.each d p l (k .z)) d.law
  refine z.elim (fun e => ?_) id
  have j : A=radial (B .x Q) (B .x A) • Q := by
    apply homothety w.triangle (horizontal m g f _)
    intro i
    have h : radial (B .x Q) (B .x A)=radial (B i Q) (B i A) := by
      cases i
      · rfl
      · exact e.1
      exact e.2
    rw [h,radial_mul (w.distinct i)]
  exact Or.inl (scalar_force w.triangle j _ _)

lemma identify {i j k : Edge} (d : Law D) (p : D ∘ Q=pull m g f Q)
    (x : i≠j) (y : i≠k) (z : j≠k) (e : f i=f j) (u : f i≠f k) :
    Jacobi.opposite m i=Jacobi.opposite m j := by
  have q := projection m g Q x y z e
  rw [w.equal_change d p e,sub_self,mul_zero,w.length i,w.length j,w.same e,sub_self,
    mul_zero,sub_zero] at q
  have b := (mul_eq_zero.mp q.symm).resolve_right (w.distinct k)
  exact g.injective (sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_right (sub_ne_zero.mpr u)))

end Newton

end
end Three.Rigidity
