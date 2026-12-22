import PhaseRatesSpin

/-! Every aligned velocity on the energy level occurs once in the parameter ellipse. -/
namespace Three.PhaseRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


def radius (t : Edge) (j : Bool) (P : Triple) :=
  axis t (!j) P.pair

def room (m : Data) (t : Edge) (j : Bool) (ℓ : V ℝ) (h : ℝ) (P : Triple) :=
  2*(h+m.potential P-toll m t j ℓ/(radius t j P ⋆₃ radius t j P))

theorem energy (w : twin m t=Jacobi.opposite m (Axial.right t))
    (k : Layout m t j ℓ e P) (n : radius t j P≠0) (a b : ℝ) :
    m.energy P (rate m t j ℓ (radius t j P) a b)=h ↔
      extra m t j ℓ (radius t j P) a b=room m t j ℓ h P := by
  have y : m.Centered (rate m t j ℓ (radius t j P) a b):=body_centered _ _
  exact PhaseKinetic.energy_iff w y n k.2.2.1.2 (along _ _ _ _ _ _ _) (around _ _ _ _ _ _ _) P

theorem launch (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (k : Layout m t j ℓ e P) (n : radius t j P≠0)
    (g : extra m t j ℓ (radius t j P) c f=room m t j ℓ h P) :
    (P,rate m t j ℓ (radius t j P) c f)∈SpinRates.states m h ℓ t j e :=
  ⟨⟨⟨k.1,k.2.1,m.body_centered _⟩,(energy w k n c f).mpr g,reconstruct l w k n c f⟩,
    ⟨k.2.2.1,aligns m t j c f k.2.2.1.2⟩,k.2.2.2⟩

theorem characterize (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    (P,U)∈SpinRates.states m h ℓ t j e ↔
    Layout m t j ℓ e P ∧ radius t j P≠0 ∧
    ∃ a b : ℝ, U=rate m t j ℓ (radius t j P) a b ∧
      extra m t j ℓ (radius t j P) a b=room m t j ℓ h P := by
  constructor
  · intro d
    have k : Layout m t j ℓ e P:=⟨d.1.1.1,d.1.1.2.1,d.2.1.1,d.2.2⟩
    have n : radius t j P≠0:=PhaseKinetic.moving (r:=(P,U)) (j:=j) (t:=t) l w d.1 d.2.1
    obtain ⟨a,b,u⟩:=extract (r:=(P,U)) (j:=j) (e:=e) l w d
    refine ⟨k,n,a,b,u,(energy w k n a b).mp ?_⟩
    change U=rate m t j ℓ (radius t j P) a b at u
    rw [←u]
    exact d.1.2.1
  rintro ⟨k,n,a,b,rfl,d⟩
  exact launch l w k n d

end
end Three.PhaseRates
