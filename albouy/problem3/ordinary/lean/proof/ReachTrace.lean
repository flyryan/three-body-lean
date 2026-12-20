import ReachComparison

/-! A preserved family is cut out inside the joint level by all successive Newtonian derivatives of its lifted position equations. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {u : Triple} {e : V ℝ} {σ : Edge → ℝ} {J : V ℝ → Prop}


open MvPolynomial

theorem on_arc {I : Set ℝ} {q v : ℝ → Triple}
    (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : Reach.free ℓ S)
    (a : m.CartesianMotion I q v)
    (l : Trace.arc I q v ⊆ m.shell h ℓ) :
    (∀ t∈I, (q t,v t)∈S) ↔ ∀ t∈I, q t∈Place.positions S := by
  constructor
  · exact fun e t i => ⟨_,e t i,rfl⟩
  intro e t i
  apply (actual s p c u n l (Trace.stable a)).mpr _ (Trace.holds i)
  rintro _ ⟨_,⟨j,d,rfl⟩,rfl⟩
  exact e j d

theorem seed (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : Reach.free ℓ S)
    (v : r∈m.shell h ℓ) :
    r∈S ↔ lifted S ≤ (Trace.ideal m r).comap baseMap := by
  have b : r∈S ↔ Trace.hull m r ⊆ S :=
    ⟨Trace.smallest s c u,fun i => i (Trace.seed v.1)⟩
  refine b.trans ?_
  rw [comparison_of_flow s p c u n (Trace.level v) (Trace.persistent m r)]
  rw [lifted,lifted,Trace.equations v.1]

theorem derivatives (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : Reach.free ℓ S)
    (v : r∈m.shell h ℓ) :
    r∈S ↔ ∀ f∈lifted S, ∀ j : ℕ, observe (relative r) (m.derivative^[j] (baseMap f))=0 := by
  rw [seed s p c u n v]
  exact ⟨fun a f i => a i,fun a f i => a f i⟩

theorem generators (S : Set Snapshot) :
    ∃ (n : ℕ) (f : Fin n → domain), Ideal.span (Set.range f)=lifted S := by
  let := phase_noetherian
  let _ : IsNoetherianRing domain :=
    isNoetherianRing_of_surjective _ _ (eval (0:Idx → domain))
      (fun x => ⟨MvPolynomial.C x,eval_C x⟩)
  exact Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian (lifted S))

end
end Three.Reach
