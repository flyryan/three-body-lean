import RulerField

/-! On a line, axial motion and first-order tangency suffice if there is velocity freedom. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {D Z : E → E}


theorem At.invariant [LinearOrder E] [IsStrictOrderedRing E]
    (w : At m h 0 S φ) (p : (equationsOf S).IsPrime)
    (f : Fixed S) (n : ¬algebraicRates S) (a : tangent S) :
    m.Invariant (equationsOf S) := by
  obtain ⟨D,d,b,u⟩ := Axial.extend w.valid w.kernel a
  obtain ⟨Z,z,l,g⟩ := Jacobi.vertical w.valid w.kernel n
  obtain ⟨t,k⟩ := w.axes_exist p
  have q := w.variation z l
  have r := w.residual d b u
  have h (j) : φ ∘ line t j=0 :=
    funext fun i => (w.vanishes _).mpr (f.held w.valid t j i).1
  have e (j) : error m φ D ∘ line t j=0 := by
    funext i
    change D (φ (line t j i))-φ (m.derivative (line t j i))=0
    rw [show φ (line t j i)=0 from congrFun (h j) i,
      (w.vanishes _).mpr (f.held w.valid t j i).2,d.zero,sub_zero]
  have m₁ := Axial.along k h
  have m₂ := q.along k (fun j => by rw [Function.comp_assoc,h j,dif_zero z])
  have m₃ := r.along k e
  have nz : (Z ∘ φ) ∘ velocity≠0 := fun y => g (fun i => congrFun y i)
  have s : φ ∘ velocity≠0 := by
    intro y
    apply g
    intro i
    rw [show φ (velocity i)=0 from congrFun y i,z.zero]
  obtain ⟨c,j⟩ := r.multiple q m₁ m₂ m₃ s (kinetic_nz w.level w.kernel z g) nz
  intro x y
  rw [←w.vanishes] at y ⊢
  have i := j x
  change D (φ x)-φ (m.derivative x)=c*Z (φ x) at i
  rwa [y,d.zero,z.zero,mul_zero,zero_sub,neg_eq_zero] at i

theorem Fixed.sufficient (f : Fixed S) (s : S ⊆ m.shell h 0)
    (p : (cartEquations S).IsPrime) (c : m.algebraicOnEnergy h S)
    (n : ¬algebraicRates S) (a : tangent S) : m.Persists S := by
  have j := (same_prime s).mp p
  obtain ⟨U,k,_⟩ := Jacobi.generic (W:=relative '' S) j
  have w : At m h 0 S (germAt U) := ⟨s,k⟩
  exact (set_iff w.valid (physical_closed s c)).mpr (w.invariant j f n a)

end
end Three.Ruler
