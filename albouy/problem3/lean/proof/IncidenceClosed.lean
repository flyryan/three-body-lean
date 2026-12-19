import IncidenceSubspace

/-! The three tests define a relatively algebraic family on the physical energy level. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


def lift (i : Fin 4) (F : Normals) : Phase :=
  eval₂ sc (Shape.list 0 ×₃ Shape.list i) F

lemma read (v : m.Valid r) (i : Fin 4) (F : Normals) :
    observe (relative r) (lift i F)=eval (probe r i) F := by
  have e (j) : observe (relative r) ∘ Shape.list j=Shape.vectors r j :=
    congrFun (Shape.read v) j
  have y (b : V Phase) (p : Normals) :
      observe (relative r) (eval₂ sc b p)=
        eval₂ ((observe (relative r)).comp sc) (observe (relative r) ∘ b) p := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [eval₂_C,eval₂_C];rfl
    | add p q i j => rw [eval₂_add,map_add,eval₂_add,i,j]
    | mul_X p i g => rw [eval₂_mul,eval₂_X,map_mul,g,eval₂_mul,eval₂_X];rfl
  rw [lift,y,show (observe (relative r)).comp sc=RingHom.id ℝ from
    RingHom.ext (read_scalar v),map_cross,e,e]
  rfl

theorem closed (m : Data) (h : ℝ) (F : Normals) :
    m.algebraicOnEnergy h (locus m h F) := by
  have s : locus m h F ⊆ m.shell h 0 := fun _ i => i.1
  have e : Family.locus m (locus m h F)=locus m h F := by
    refine Set.Subset.antisymm (fun r i => ⟨Family.level s i,fun j => ?_⟩) (Family.sub s)
    rw [←read i.1]
    apply i.2
    rintro _ ⟨q,k,rfl⟩
    rw [read (s k).1]
    exact k.2 j
  exact e ▸ Family.closed s

theorem Case.locus (w : Case m h S) (g : Generator S F) : S=Incidence.locus m h F := by
  refine Set.Subset.antisymm (fun r j => ⟨w.shell j,fun i => ?_⟩)
    (fun r j => (w.criterion j.1).mpr (fun i => (g.zero _).mpr (j.2 i)))
  exact (g.zero _).mp ((w.criterion (w.shell j)).mp j i)

end
end Three.Incidence
