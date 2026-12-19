import RadialNonzero

/-! A relation means a formally nonzero polynomial. This simpler
definition is justified by independence on the full level. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial Symmetry MvPolynomial Restriction

def Relation {ι : Type} (w : Snapshot → ι → ℝ) (S : Set Snapshot) : Prop :=
  ∃ f : MvPolynomial ι ℝ, f≠0 ∧ ∀ r∈S, eval (w r) f=0

variable {ι : Type} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {v : ι → Phase} {w : Snapshot → ι → ℝ} {r : Snapshot}

lemma into (u : ∀ i, v i∈Shape.ring) (f : MvPolynomial ι ℝ) : eval₂Hom sc v f∈Shape.ring := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C];exact Shape.pair.real _
  | add p q i j => rw [map_add];exact Shape.ring.add_mem i j
  | mul_X p i b => rw [map_mul,eval₂Hom_X'];exact Shape.ring.mul_mem b (u _)

lemma observe_eval (t : m.Valid r) (b : observe (relative r) ∘ v=w r) (f) :
    observe (relative r) (eval₂Hom sc v f)=eval (w r) f := by
  have z : (observe (relative r)).comp (eval₂Hom sc v)=eval (w r) := by
    apply MvPolynomial.ringHom_ext
    · intro a;rw [RingHom.comp_apply,eval₂Hom_C,eval_C,read_scalar t]
    intro i
    rw [RingHom.comp_apply,eval₂Hom_X',eval_X]
    exact congrFun b i
  exact DFunLike.congr_fun z f

lemma translate (s : S ⊆ m.shell h ℓ) (e : ∀ {r}, m.Valid r → observe (relative r) ∘ v=w r) :
    Relation w S ↔ ¬Clear (equationsOf S) v := by
  constructor
  · rintro ⟨f,n,x⟩ b
    apply n
    apply b
    rintro _ ⟨r,i,rfl⟩
    rw [observe_eval (s i).1 (e (s i).1),x r i]
  intro z
  unfold Clear Three.Radial.Free at z
  push Not at z
  obtain ⟨f,k,u⟩ := z
  exact ⟨f,u,fun r i => by
    rw [←observe_eval (s i).1 (e (s i).1)]
    exact k _ (Set.mem_image_of_mem _ i)⟩

lemma signifies (s : S ⊆ m.shell h ℓ) (u : ∀ i, v i∈Shape.ring)
    (a : Clear (Full m h ℓ) v) (b : ¬Clear (equationsOf S) v) : Shape.extra m h ℓ S := by
  refine (Shape.criterion s).mpr (fun k => b (fun f i => ?_))
  exact a _ (k _ (into u f) i)

lemma four_iff (s : S ⊆ m.shell h ℓ) (e) :
    Relation (four e) S ↔ ¬Clear (equationsOf S) (single e) :=
  translate s (fun v => four_read v e)

lemma six_iff (s : S ⊆ m.shell h ℓ) :
    Relation six S ↔ ¬Clear (equationsOf S) all :=
  translate s six_read

theorem four_free (m : Data) (h) (ℓ) (e) : ¬Relation (four e) (m.shell h ℓ) := by
  rw [four_iff (Set.Subset.refl _)]
  exact not_not.mpr (single_clear m h ℓ e)

theorem six_free (m : Data) (h) (l : ℓ≠0) : ¬Relation six (m.shell h ℓ) := by
  rw [six_iff (Set.Subset.refl _)]
  exact not_not.mpr (all_clear m h l)

end
end Three.RealPhase.Data.Radial
