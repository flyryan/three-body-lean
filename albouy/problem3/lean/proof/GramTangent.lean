import GramSeparate
import GramAdjoin

/-! A field derivation fixing a Gram matrix is infinitesimal rotation
at rank two or higher, provided the chosen pair has nonsingular Gram
matrix and its first vector has nonzero square. Zero triple products
are differentiated as field identities, never as squared equations. -/
namespace Three.Symmetry.Gram
noncomputable section
open RealPhase

variable {E : Type} [Field E] [CharZero E] {Z : E → E} {x y v a : V E}

lemma ortho (d : Law Z) (h : Z (v ⋆₃ v)=0) : v ⋆₃ (Z ∘ v)=0 := by
  rw [dif_sq d] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

omit [CharZero E] in
lemma entry (d : Law Z) (h : Z (x ⋆₃ v)=0) (u : Moves Z 0 a x) :
    x ⋆₃ (Z ∘ v - a ×₃ v)=0 := by
  rw [dif_dot d,u,turn,zero_smul,zero_add] at h
  rw [dot_sub,dot_cycle,cross_flip x a]
  simp only [dot3,Pi.neg_apply] at h ⊢
  linear_combination h

lemma extend (d : Law Z) (b : det2 x y≠0)
    (p : Moves Z 0 a x) (q : Moves Z 0 a y)
    (r : Z (x ⋆₃ v)=0) (s : Z (y ⋆₃ v)=0) (w : Z (v ⋆₃ v)=0) :
    Moves Z 0 a v := by
  rw [Moves,turn,zero_smul,zero_add]
  apply sub_eq_zero.mp
  have u := entry d r p
  have t := entry d s q
  by_cases k : (x ×₃ y) ⋆₃ v=0
  · have i : Moves Z 0 a (x ×₃ y) := by simpa using p.wedge d q
    have n : (x ×₃ y) ⋆₃ (x ×₃ y)≠0 := by rw [cross_sq];exact b
    exact perp_zero n u t (entry d (by rw [k,d.zero]) i)
  exact perp_zero k u t (by rw [dot_sub,ortho d w,orthogonal,sub_zero])

lemma rigid {C : Set (V E)} (d : Law Z) (b : det2 x y≠0) (n : x ⋆₃ x≠0)
    (hx : x∈C) (hy : y∈C) (h : ∀ i∈C, ∀ j∈C, Z (i ⋆₃ j)=0) :
    ∃ a : V E, ∀ v∈C, Moves Z 0 a v := by
  have c := h _ hx _ hy
  rw [dif_dot d,dot_comm (Z ∘ x)] at c
  obtain ⟨l,p,q⟩ := angular_covector n b (ortho d (h _ hx _ hx)) (ortho d (h _ hy _ hy)) c
  have t (v : V E) (s : Z ∘ v=v ×₃ l) : Moves Z 0 (-l) v := by
    rw [Moves,turn,zero_smul,zero_add,s,cross_flip v l]
    funext i
    fin_cases i <;> simp [cross] <;> ring
  exact ⟨-l,fun _ k => extend d b (t x p) (t y q) (h _ hx _ k) (h _ hy _ k) (h _ k _ k)⟩

#print axioms rigid
end
end Three.Symmetry.Gram
