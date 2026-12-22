import PhaseBarrierCases

/-! The exact physical projection test counts starting velocities on ordinary motions. -/
namespace Three.PhaseBarrier
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


def Realized (m : Data) (S : Set Snapshot) (P U : Triple) :=
  ∃ I p v, m.CartesianMotion I p v ∧ (0:ℝ)∈I ∧ p 0=P ∧ v 0=U ∧
    ∀ s∈I, (p s,v s)∈S

theorem launches (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    Realized m (SpinRates.states m h ℓ t j e) P U ↔ (P,U)∈SpinRates.states m h ℓ t j e := by
  constructor
  · rintro ⟨I,p,v,_,i,rfl,rfl,k⟩
    exact k 0 i
  intro a
  obtain ⟨I,p,v,i,r,s,c⟩:=m.local_existence a.1.1
  refine ⟨I,p,v,c,i,r,s,fun _ g=>PhaseRegion.stays l w h j e c i g ?_⟩
  rwa [r,s]

theorem possible (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    (∃ U, Realized m (SpinRates.states m h ℓ t j e) P U) ↔
      Layout m t j ℓ e P ∧ toll m t j ℓ≤capacity m t j h P := by
  simpa only [launches l w] using (positions (h:=h) (j:=j) (P:=P) (e:=e) l w)

theorem single (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    (∃! U, Realized m (SpinRates.states m h ℓ t j e) P U) ↔
      Layout m t j ℓ e P ∧ toll m t j ℓ=capacity m t j h P := by
  constructor
  · rintro ⟨U,a,b⟩
    obtain ⟨k,d⟩:=(possible l w).mp ⟨U,a⟩
    refine ⟨k,d.eq_or_lt.resolve_right ?_⟩
    intro z
    obtain ⟨F,i,g⟩:=continuum l w k z
    have s (x : ℝ) : F x=U:=b _ ((launches l w).mpr (g x).1)
    exact zero_ne_one (i ((s 0).trans (s 1).symm))
  rintro ⟨k,d⟩
  exact ⟨_,(launches l w).mpr ((boundary l w k d).mpr rfl),
    fun _ g=>(boundary l w k d).mp ((launches l w).mp g)⟩

theorem many (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    (∃ F : ℝ→Triple, Function.Injective F ∧
      ∀ x, Realized m (SpinRates.states m h ℓ t j e) P (F x)) ↔
      Layout m t j ℓ e P ∧ toll m t j ℓ<capacity m t j h P := by
  constructor
  · rintro ⟨F,i,g⟩
    obtain ⟨k,d⟩:=(possible l w).mp ⟨F 0,g 0⟩
    refine ⟨k,d.eq_or_lt.resolve_left ?_⟩
    intro z
    obtain ⟨U,_,a⟩:=(single l w).mpr ⟨k,z⟩
    exact zero_ne_one (i ((a _ (g 0)).trans (a _ (g 1)).symm))
  rintro ⟨k,d⟩
  obtain ⟨F,i,v⟩:=continuum l w k d
  exact ⟨F,i,fun x=>(launches l w).mpr (v x).1⟩

end
end Three.PhaseBarrier
