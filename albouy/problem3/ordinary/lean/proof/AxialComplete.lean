import AxialResidual

/-! One first-order test suffices at a matched pair when the velocities have algebraic freedom. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {t : Edge} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {A Z : E → E}


theorem Sample.invariant [LinearOrder E] [IsStrictOrderedRing E] 
    (w : Sample m h t S φ) (n : ¬algebraicRates S) (y : tangent S) : m.Invariant (equationsOf S) := by
  have v : ∀ r∈S, m.Valid r := fun _ i => (w.level i).1
  obtain ⟨D,d,b,u⟩ := extend v w.kernel y
  obtain ⟨Z,z,l,g⟩ := Jacobi.vertical v w.kernel n
  have q := w.variation z l
  have r := w.residual d b u
  have k := axes_nz w.level w.kernel w.tri t
  have m₁ := along k (fun j => (w.held j).1)
  have m₂ := q.along k (w.held_change z)
  have m₃ := r.along k (w.held_error d)
  have f : (Z ∘ φ) ∘ velocity≠0 := fun a => g (fun i => congrFun a i)
  have s : φ ∘ velocity≠0 := by
    intro a
    apply g
    intro i
    rw [show φ (velocity i)=0 from congrFun a i,z.zero]
  obtain ⟨c,e⟩ := r.multiple q m₁ m₂ m₃ s (kinetic_nz w.level w.kernel z g) f
  intro x a
  rw [←w.kernel,RingHom.mem_ker] at a ⊢
  have i := e x
  change D (φ x)-φ (m.derivative x)=c*Z (φ x) at i
  rwa [a,d.zero,z.zero,mul_zero,zero_sub,neg_eq_zero] at i

theorem converse (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (b : ∃ r∈S, area r≠0)
    (n : ¬algebraicRates S) (g : m.isosceles S) (a : tangent S) : m.Persists S := by
  obtain ⟨t,v⟩ := choose.mp g
  obtain ⟨U,k,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Sample m h t S (germAt U) := ⟨s,v,k,b⟩
  exact (set_iff (m:=m) (fun _ i => (s i).1) (physical_closed s c)).mpr (w.invariant n a)

end
end Three.Axial
