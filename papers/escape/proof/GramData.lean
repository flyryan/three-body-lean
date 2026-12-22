import GramMomentum
import GramTable

/-! Ordinary data visible without an external direction. Use the
adjacent position and velocity differences in that order. -/
namespace Three.RealPhase.Data.Shape
noncomputable section
open MvPolynomial Symmetry Symmetry.Gram

abbrev Poly := MvPolynomial (Fin 4 × Fin 4) ℝ
def vectors (r : Snapshot) : Fin 4 → V ℝ :=
  ![r.1.b-r.1.a,r.1.c-r.1.b,r.2.b-r.2.a,r.2.c-r.2.b]
def gram (r : Snapshot) (ij : Fin 4 × Fin 4) := vectors r ij.1 ⋆₃ vectors r ij.2
def extra (m : Data) (h : ℝ) (ℓ : V ℝ) (S : Set Snapshot) : Prop :=
  ∃ f : Poly, (∀ r∈S, eval (gram r) f=0) ∧ ∃ r∈m.shell h ℓ, eval (gram r) f≠0

def list : Fin 4 → V Phase := ![Xcol,Ycol,edgeV .x,edgeV .y]
def lift : Poly →+* Phase := table sc list
def ring : Subring Phase := lift.range

lemma member (i) : list i∈coords.C := by
  fin_cases i <;> simp [list,coords,columns,Xcol,Ycol]

lemma pair : coords.Pairs Shape.ring := by
  apply pairs (f:=list)
  intro v k
  simp only [coords,columns,Set.mem_insert_iff,Set.mem_singleton_iff] at k
  rcases k with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

variable {m : Data} {P : Ideal Phase} {ℓ ω : V ℝ} {h : ℝ}
  {r : Snapshot} {S : Set Snapshot} {D : Phase → Phase}

lemma read (v : m.Valid r) : (fun i => observe (relative r) ∘ list i)=vectors r := by
  have e : observe (relative r)=atState (r.1.admissible.mpr v.1) r.2.pair := sample_eq _ _
  funext i
  fin_cases i
  · exact (Tilt.read_pair v).1
  · exact (Tilt.read_pair v).2
  · change observe (relative r) ∘ edgeV .x=r.2.b-r.2.a
    rw [e,at_v,Triple.ex]
  · change observe (relative r) ∘ edgeV .y=r.2.c-r.2.b
    rw [e,at_v,Triple.ey]

lemma eval_lift (v : m.Valid r) (f : Poly) :
    observe (relative r) (lift f)=eval (gram r) f := by
  rw [lift,Symmetry.Gram.value sc list _ (read_scalar v),read v]
  rfl

lemma iff_mem (s : S ⊆ m.shell h ℓ) (f : Poly) :
    lift f∈equationsOf S ↔ ∀ r∈S, eval (gram r) f=0 := by
  constructor
  · intro k r a
    rw [←eval_lift (s a).1]
    exact k _ (Set.mem_image_of_mem _ a)
  rintro k _ ⟨r,a,rfl⟩
  rw [eval_lift (s a).1,k r a]

theorem criterion (s : S ⊆ m.shell h ℓ) :
    extra m h ℓ S ↔ ¬Agrees Shape.ring (equationsOf S) (equationsOf (m.shell h ℓ)) := by
  constructor
  · rintro ⟨f,u,r,k,w⟩ a
    have t := a _ ⟨f,rfl⟩ ((iff_mem s f).mpr u)
    exact w ((iff_mem (Set.Subset.refl (m.shell h ℓ)) f).mp t r k)
  intro n
  by_contra bad
  apply n
  rintro _ ⟨f,rfl⟩ k
  apply (iff_mem (Set.Subset.refl (m.shell h ℓ)) f).mpr
  intro r t
  by_contra w
  exact bad ⟨f,(iff_mem s f).mp k,r,t,w⟩

lemma fixed (a : m.Spin ω D) : ∀ x∈Shape.ring, D x=0 :=
  Symmetry.Gram.motion (b:=coords) (P:=⊥) (a:=sc ∘ ω)
    ⟨a.change.law,a.const,a.turns,by
      intro f k
      rw [Ideal.mem_bot] at k ⊢
      rw [k,a.change.law.zero]⟩ member

lemma action (a : m.Spin ω D) (w : Maintains D P) :
    coords.Action P Shape.ring (sc ∘ ω) :=
  ⟨D,⟨a.change.law,a.const,a.turns,w⟩,fixed a⟩

end
end Three.RealPhase.Data.Shape
