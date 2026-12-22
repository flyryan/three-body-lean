import PhaseViewChoose

/-! The phase variation really moves the chosen component of the physical vector. -/
namespace Three.PhaseView
noncomputable section
open ZPlane LogPole LinePole IsoRatio PhaseAxis
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}
  {C ω : E}
  {w w' : E}


omit [CharZero E] in
theorem View.changed (m : View F X w i z C b) (n : w≠0)
    (l : Law D) (k : ∀ t,F t=0 → D t=0) (q : D w=0)
    (v : D (X i/w/C)= -b) : D (X i)≠0 := by
  intro e
  rw [quotient l m.nc,quotient l n,k _ m.fc,q,e] at v
  exact (neg_ne_zero.mpr m.nb) (by simpa using v.symm)

theorem direction [LinearOrder E] [IsStrictOrderedRing E]
    (roots : Umbilic.Roots E)
    (m : TurnShape.State F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (p : 0<e) (r₀ : β/α=c e) (f : ∀ a,F (c a)=0)
    (a : Axis F X U w w' s) (g : X ×₃ U≠0) (q : w=x ∨ w=y) :
    ∃ i D, slip X U w w' i≠0 ∧ Law D ∧ (∀ b,F b=0 → D b=0) ∧
      D x=0 ∧ D y=0 ∧ D u=0 ∧ D v=0 ∧ D (X i)≠0 := by
  obtain ⟨i,z,C,b,j,o⟩:=choose a roots g
  obtain ⟨D,l,k,k₁,k₂,k₃,k₄,k₅,_⟩:=
    PhasePair.angular m t p r₀ f o.fz o.nz q o.unit o.first o.second
  have h : D w=0:=q.elim (fun s=>by rw [s,k₁]) (fun s=>by rw [s,k₂])
  exact ⟨i,D,j,l,k,k₁,k₂,k₃,k₄,o.changed a.nx l k h k₅⟩

end
end Three.PhaseView
