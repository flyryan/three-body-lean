import ShearCut

/-! Recovery from the ideal of ordinary position equations and their Newtonian derivatives. -/
namespace Three.Shear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SquareClasses
variable {E : Type} [Field E] {D F : E → E} {x y : V E} {d : Law D}
  {B : Subring E} {i j k : E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot} {φ : Phase →+* E}
  {N n : ℕ} {f : Fin n → R}


theorem classify (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (k : (cartEquations S).height=(positionEquations S).height+4) :
    (m.algebraicOnEnergy h S ∧ m.Persists S) ↔
      ∃ (n : ℕ) (f : Fin n → R) (N : ℕ), Ideal.span (Set.range f)=positionEquations S ∧
        Reach.stop m (RealPhase.pos ∘ f) N ∧ S=Reach.cut m h ℓ (RealPhase.pos ∘ f) N := by
  constructor
  · rintro ⟨c,u⟩
    obtain ⟨n,f,a⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
      (IsNoetherian.noetherian (positionEquations S))
    obtain ⟨N,b⟩ := Reach.terminates m (RealPhase.pos ∘ f)
    exact ⟨n,f,N,a,b,finite_test s p c u k a b⟩
  rintro ⟨n,f,N,_,b,rfl⟩
  exact ⟨Reach.cut_closed m _ N h ℓ,Reach.cut_persistent b h ℓ⟩

theorem rigidity (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (v : C ⊆ m.shell h ℓ) (j : (cartEquations C).IsPrime)
    (e : m.algebraicOnEnergy h C) (l : m.Persists C)
    (a : (cartEquations C).height=(positionEquations C).height+4) :
    S=C ↔ positionEquations S=positionEquations C := by
  refine ⟨fun i => congrArg positionEquations i,fun i => ?_⟩
  exact Set.Subset.antisymm ((compare v j e l a s u).mpr i.ge)
    ((compare s p c u k v l).mpr i.le)

set_option maxHeartbeats 600000 in
theorem ordinary {I : Set ℝ} {q v : ℝ → Triple} {t : ℝ}
    (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (a : m.CartesianMotion I q v) (i : t∈I) (l : (q t,v t)∈m.shell h ℓ) :
    (q t,v t)∈S ↔ ∀ f∈positionEquations S, ∀ y∈I, MvPolynomial.eval (q y).pair f=0 := by
  have b : Trace.arc I q v ⊆ m.shell h ℓ := by
    rintro _ ⟨y,j,rfl⟩
    exact (m.shell_real h ℓ).2.1 a i j l
  refine ⟨fun g f d y j => d (q y,v y) (u a i j g),fun g => ?_⟩
  apply (stable s p c u k b (Trace.stable a)).mpr _ (Trace.holds i)
  rintro f d _ ⟨y,j,rfl⟩
  exact g f d y j

end
end Three.Shear
