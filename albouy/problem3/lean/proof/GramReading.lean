import GramFrame

/-! Passing the frame conditions to the fraction field. A nonzero
evaluation on the real family suffices for each required denominator. -/
namespace Three.Symmetry.Gram.Coordinates
noncomputable section
open RealPhase RealPhase.Data
variable {A E : Type} [CommRing A] [Field E] {b : Coordinates A} {P J : Ideal A}
  {S : Subring A} {r : A →+* ℝ} {n v : V ℝ} {φ : A →+* E} {Z : E → E}

structure Reading (b : Coordinates A) (J : Ideal A) (φ : A →+* E) (Z : E → E) : Prop where
  law : Law Z
  ker : ∀ f, φ f=0 ↔ f∈J
  base : ∀ t, Z (φ (b.c t))=0
  dot : ∀ x∈b.C, ∀ y∈b.C, Z ((φ ∘ x) ⋆₃ (φ ∘ y))=0

lemma Pairs.reading (u : b.Pairs S) (d : Law Z) (k : ∀ f, φ f=0 ↔ f∈J)
    (fixed : ∀ f∈S, Z (φ f)=0) : b.Reading J φ Z := by
  refine ⟨d,k,fun t => fixed _ (u.real t),?_⟩
  intro x hx y hy
  rw [←map_dot]
  exact fixed _ (u.dot x hx y hy)

namespace Reading
variable (t : b.Reading J φ Z)
include t

lemma normal (w : V ℝ) : Z ∘ (φ ∘ (b.c ∘ w))=0 := funext fun _ => t.base _

lemma axis {x : V A} (l : Z (φ (b.read n x))=0) :
    (φ ∘ (b.c ∘ n)) ⋆₃ (Z ∘ (φ ∘ x))=0 := by
  rwa [read,map_dot,dif_dot t.law,t.normal,zero_dot,zero_add] at l

lemma nz (p : b.Point P r) (i : J≤P) {f : A} (h : r f≠0) : φ f≠0 :=
  fun e => h (p.zero _ (i ((t.ker _).mp e)))

lemma pair (p : b.Point P r) (i : J≤P) : det2 (φ ∘ b.x) (φ ∘ b.y)≠0 := by
  have k := t.nz p i (f:=(b.x ×₃ b.y) ⋆₃ (b.x ×₃ b.y)) (by
    rw [map_dot,map_cross];exact (norm_positive p.triangle).ne')
  rwa [map_dot,map_cross,cross_sq] at k

lemma first (p : b.Point P r) (i : J≤P) : (φ ∘ b.x) ⋆₃ (φ ∘ b.x)≠0 := by
  rw [←map_dot]
  exact t.nz p i (by rw [map_dot];exact (norm_positive p.first).ne')

lemma done (k : ∀ y∈b.C, Z ∘ (φ ∘ y)=0) : ∀ f, Z (φ f)=0 :=
  b.determines (t.law.pre φ) t.base k

variable [CharZero E]
lemma moves (p : b.Point P r) (i : J≤P) :
    ∃ a, ∀ y∈b.C, Moves Z 0 a (φ ∘ y) := by
  let F : V A → V E := fun y => φ ∘ y
  have h : ∀ x∈F '' b.C, ∀ y∈F '' b.C, Z (x ⋆₃ y)=0 := by
    rintro _ ⟨a,k,rfl⟩ _ ⟨w,l,rfl⟩
    exact t.dot _ k _ l
  obtain ⟨a,v⟩ := rigid t.law (t.pair p i) (t.first p i)
    (Set.mem_image_of_mem F b.hx) (Set.mem_image_of_mem F b.hy) h
  exact ⟨a,fun _ k => v _ (Set.mem_image_of_mem F k)⟩

lemma still (p : b.Point P r) (i : J≤P) (x : Z ∘ (φ ∘ b.x)=0)
    (y : Z ∘ (φ ∘ b.y)=0) : ∀ f, Z (φ f)=0 := by
  apply t.done
  intro v k
  have l : Moves Z 0 0 (φ ∘ b.x) := by rw [Moves,turn,zero_smul,zero_cross,zero_add,x]
  have u : Moves Z 0 0 (φ ∘ b.y) := by rw [Moves,turn,zero_smul,zero_cross,zero_add,y]
  have s := Gram.extend t.law (t.pair p i) l u (t.dot _ b.hx _ k) (t.dot _ b.hy _ k) (t.dot _ k _ k)
  rwa [Moves,turn,zero_smul,zero_cross,zero_add] at s

end Reading
end
end Three.Symmetry.Gram.Coordinates
