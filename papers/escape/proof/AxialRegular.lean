import AxialFamily

/-! A single polynomial with a transverse first variation controls first-order tangency at a height-one prime. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction


theorem regular {A : Type} [CommRing A] {φ : R →+* A} {T : R → A} {D : R → R}
    {P : Ideal A} {J : Ideal R} (p : P.IsPrime) (e : ∀ f, f∈J ↔ φ f∈P)
    (g : J.IsPrime) (h : J.height=1) (d : Law D) (s : Rule φ T)
    {f} (m : f∈J) (n : D f∉J) (l : T f∈P) : ∀ x∈J, T x∈P := by
  obtain ⟨q,b⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h).principal
  change J=Ideal.span {q} at b
  have a : q∈J := by rw [b];exact Ideal.mem_span_singleton.mpr (dvd_refl _)
  rw [b] at m
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp m
  have z : φ y∉P := by
    intro i
    apply n
    rw [d.mul]
    exact J.add_mem (J.mul_mem_left _ ((e _).mpr i)) (J.mul_mem_right _ a)
  rw [s.mul] at l
  have t := (p.mem_or_mem ((P.add_mem_iff_left (P.mul_mem_right _ ((e _).mp a))).mp l)).resolve_right z
  intro x i
  rw [b] at i
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp i
  rw [s.mul]
  exact P.add_mem (P.mul_mem_right _ t) (P.mul_mem_right _ ((e _).mp a))

end
end Three.Axial
