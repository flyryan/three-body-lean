import GramAdjoin

/-! Two separate applications use all phase columns or just the
two position columns. The marked columns give the reference triangle. -/
namespace Three.Symmetry.Gram
noncomputable section

structure Coordinates (A : Type) [CommRing A] where
  c : ℝ →+* A
  C : Set (V A)
  x : V A
  y : V A
  hx : x∈C
  hy : y∈C
  determines : ∀ {E : Type} [Field E] {φ : A →+* E} {z : A → E}, Rule φ z →
    (∀ a, z (c a)=0) → (∀ p∈C, z ∘ p=0) → ∀ f, z f=0

namespace Coordinates
variable {A : Type} [CommRing A] (b : Coordinates A)

structure Pairs (S : Subring A) : Prop where
  real : ∀ t, b.c t∈S
  dot : ∀ u∈b.C, ∀ v∈b.C, u ⋆₃ v∈S

structure Rotation (a : V A) (D : A → A) (P : Ideal A) : Prop where
  law : Law D
  base : ∀ t, D (b.c t)=0
  turns : ∀ z∈b.C, D ∘ z=a ×₃ z
  stable : Maintains D P

def Action (P : Ideal A) (S : Subring A) (a : V A) :=
  ∃ D, b.Rotation a D P ∧ ∀ v∈S, D v=0

structure Point (P : Ideal A) (r : A →+* ℝ) : Prop where
  real : ∀ t, r (b.c t)=t
  zero : ∀ f∈P, r f=0
  triangle : (r ∘ b.x) ×₃ (r ∘ b.y)≠0

def read (u : V ℝ) (z : V A) := (b.c ∘ u) ⋆₃ z

variable {b} {D : A → A} {P : Ideal A} {a : V A} {S : Subring A}
  {r : A →+* ℝ} {u : V ℝ} {z : V A}

lemma Point.vec (p : b.Point P r) (v : V ℝ) : r ∘ (b.c ∘ v)=v :=
  funext fun _ => p.real _

lemma Point.first (p : b.Point P r) : r ∘ b.x≠0 :=
  fun h => p.triangle (by rw [h,zero_cross])

lemma Rotation.der (t : b.Rotation a D P) (l : z∈b.C) (v) :
    D (b.read v z)=(b.c ∘ v) ⋆₃ (a ×₃ z) := by
  rw [read,dif_dot t.law,show D ∘ (b.c ∘ v)=0 from funext fun _ => t.base _,
    zero_dot,zero_add,t.turns _ l]

lemma Rotation.val (t : b.Rotation a D P) (l : z∈b.C) (p : b.Point P r) (v) :
    r (D (b.read v z))=v ⋆₃ ((r ∘ a) ×₃ (r ∘ z)) := by
  rw [t.der l,map_dot,map_cross,p.vec]

lemma variable_axis (all : ∀ a, b.Action P S (b.c ∘ a)) (a : V A) : b.Action P S a := by
  choose d s v using fun (i : Fin 3) => all (unit i)
  let f := fun x => a 0*d 0 x+a 1*d 1 x+a 2*d 2 x
  refine ⟨f,⟨(((s 0).law.scale _).plus ((s 1).law.scale _)).plus ((s 2).law.scale _),?_,?_,?_⟩,?_⟩
  · intro t
    simp only [f,(s 0).base,(s 1).base,(s 2).base,mul_zero,add_zero]
  · intro y h
    have e : a=a 0 • (b.c ∘ unit 0)+a 1 • (b.c ∘ unit 1)+a 2 • (b.c ∘ unit 2) := by
      funext i
      fin_cases i <;> simp [unit]
    rw [e,sum_cross,sum_cross,scaled_cross,scaled_cross,scaled_cross,
      ←(s 0).turns _ h,←(s 1).turns _ h,←(s 2).turns _ h]
    rfl
  · intro x k
    exact P.add_mem (P.add_mem (P.mul_mem_left _ ((s 0).stable x k))
      (P.mul_mem_left _ ((s 1).stable x k))) (P.mul_mem_left _ ((s 2).stable x k))
  intro x k
  simp only [f,v 0 x k,v 1 x k,v 2 x k,mul_zero,add_zero]

end Coordinates
end
end Three.Symmetry.Gram
