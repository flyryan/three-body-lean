import GramCoordinates
import GramTangent

/-! Three linear readings provide a frame on the open set of a
noncollinear real member. Rotate about a fixed axis twice, then
about the moving first column. -/
namespace Three.Symmetry.Gram.Coordinates
noncomputable section
open RealPhase RealPhase.Data
variable {A : Type} [CommRing A] {b : Coordinates A} {P J : Ideal A}
  {S : Subring A} {r : A →+* ℝ} {n v : V ℝ}

def frame (b : Coordinates A) (S : Subring A) (n v : V ℝ) :=
  more (more (more S (b.read n b.x)) (b.read v b.x)) (b.read n b.y)

structure Good (b : Coordinates A) (r : A →+* ℝ) (n v : V ℝ) : Prop where
  axes : (n ×₃ v) ⋆₃ (r ∘ b.x)≠0
  right : ((r ∘ b.x) ×₃ (r ∘ b.y)) ⋆₃ n≠0

lemma moving (p : b.Point P r) (q : P.IsPrime) (a : Agrees S P J)
    (all : ∀ w, b.Action P S (b.c ∘ w)) :
    ∃ n v, b.Good r n v ∧ Agrees (b.frame S n v) P J := by
  let x := r ∘ b.x
  let y := r ∘ b.y
  let n := x ×₃ y
  let v := n ×₃ x
  have z : n≠0 := p.triangle
  have l : v≠0 := Trace.orthogonal_cross z p.first (cross_dot_l _ _)
  have u : x ×₃ n≠0 := Trace.orthogonal_cross p.first z
    (by rw [dot_comm];exact cross_dot_l _ _)
  have pick : b.Good r n v := by
    refine ⟨?_,(norm_positive z).ne'⟩
    change (n ×₃ v) ⋆₃ x≠0
    rw [cycle_dot,cycle_dot,cross_flip x n]
    change (-v) ⋆₃ v≠0
    rw [show (-v) ⋆₃ v= -(v ⋆₃ v) from by simp [dot3];ring]
    exact neg_ne_zero.mpr (norm_positive l).ne'
  refine ⟨n,v,pick,?_⟩
  obtain ⟨d₁,t₁,k₁⟩ := all (x ×₃ n)
  have m₁ : d₁ (b.read n b.x)∉P := by
    intro h
    have i := p.zero _ h
    rw [t₁.val b.hx p,p.vec,dot_comm,←dot_cycle] at i
    exact (norm_positive u).ne' i
  have a₁ := adjoin b.c q t₁.law t₁.stable k₁ m₁ a
  obtain ⟨d₂,t₂,k₂⟩ := all n
  have m₂ : d₂ (b.read v b.x)∉P := by
    intro h
    have i := p.zero _ h
    rw [t₂.val b.hx p,p.vec] at i
    exact (norm_positive l).ne' i
  have c₂ : d₂ (b.read n b.x)=0 := by rw [t₂.der b.hx,dot_cycle,cross_self,zero_dot]
  have a₂ := adjoin b.c q t₂.law t₂.stable (fixed t₂.law k₂ c₂) m₂ a₁
  obtain ⟨d₃,t₃,k₃⟩ := variable_axis all b.x
  have m₃ : d₃ (b.read n b.y)∉P := by
    intro h
    have i := p.zero _ h
    rw [t₃.val b.hy p] at i
    exact (norm_positive z).ne' i
  have c₃ (w) : d₃ (b.read w b.x)=0 := by rw [t₃.der b.hx,cross_self,dot_zero]
  exact adjoin b.c q t₃.law t₃.stable
    (fixed t₃.law (fixed t₃.law k₃ (c₃ n)) (c₃ v)) m₃ a₂

#print axioms moving
end
end Three.Symmetry.Gram.Coordinates
