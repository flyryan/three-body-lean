import GramReading

/-! With a fixed nonzero angular vector only one extra frame
reading is needed. The orbit need not have a preferred first edge. -/
namespace Three.Symmetry.Gram.Coordinates
noncomputable section
open RealPhase RealPhase.Data
variable {A : Type} [CommRing A] {b : Coordinates A} {P J : Ideal A}
  {S : Subring A} {r : A →+* ℝ} {ℓ : V ℝ} {v : V A}

lemma proportional {F : Type} [Field F] {a y : V F} (h : a ×₃ y=0)
    (n : a ⋆₃ a≠0) : ∃ c : F, y=c • a := by
  have e := double_cross a a y
  rw [h,cross_zero] at e
  refine ⟨(a ⋆₃ a)⁻¹*(a ⋆₃ y),?_⟩
  rw [mul_smul,sub_eq_zero.mp e.symm,inv_smul_smul₀ n]

lemma Point.edge (p : b.Point P r) (l : ℓ≠0) :
    ∃ v∈b.C, ℓ ×₃ (r ∘ v)≠0 := by
  by_cases k : ℓ ×₃ (r ∘ b.x)=0
  · refine ⟨_,b.hy,?_⟩
    intro q
    obtain ⟨a,t⟩ := proportional k (norm_positive l).ne'
    obtain ⟨u,w⟩ := proportional q (norm_positive l).ne'
    exact p.triangle (by rw [t,w,scaled_cross,cross_scaled,cross_self,smul_zero,smul_zero])
  exact ⟨_,b.hx,k⟩

def Direction (b : Coordinates A) (J : Ideal A) (ℓ : V ℝ) : Prop :=
  ∀ {E : Type} [Field E] [CharZero E] {φ : A →+* E} {Z : E → E}, b.Reading J φ Z →
    ∀ a : V E, (∀ y∈b.C, Moves Z 0 a (φ ∘ y)) → a ×₃ (φ ∘ (b.c ∘ ℓ))=0

lemma Direction.enough (g : b.Direction J ℓ) (p : b.Point P r) (i : J≤P)
    (s : b.Pairs S) (l : ℓ≠0) (u : v∈b.C) (k : ℓ ×₃ (r ∘ v) ≠ 0) :
    Enough (more S (b.read (ℓ ×₃ (r ∘ v)) v)) J := by
  intro E _ _ φ Z d ker fix
  have t := s.reading d ker (fun f j => fix f (sub _ j))
  obtain ⟨a,act⟩ := t.moves p i
  have h := g t a act
  rw [cross_flip,neg_eq_zero] at h
  have e := t.nz p i (f:=(b.c ∘ ℓ) ⋆₃ (b.c ∘ ℓ)) (by
    rw [map_dot,p.vec];exact (norm_positive l).ne')
  rw [map_dot] at e
  obtain ⟨c,w⟩ := proportional h e
  let q := ℓ ×₃ (r ∘ v)
  have j := t.nz p i (f:=(b.c ∘ q) ⋆₃ ((b.c ∘ ℓ) ×₃ v)) (by
    rw [map_dot,p.vec,map_cross r,p.vec];exact (norm_positive k).ne')
  rw [map_dot,map_cross φ] at j
  have z := t.axis (n:=q) (x:=v) (fix _ (mem _))
  rw [act _ u,turn,zero_smul,zero_add,w,scaled_cross,dot_mul] at z
  have zc := (mul_eq_zero.mp z).resolve_right j
  apply t.done
  intro y hy
  rw [act _ hy,turn,zero_smul,zero_add,w,zc,zero_smul,zero_cross]

theorem axial (p : b.Point P r) (q : P.IsPrime) (j : J.IsPrime) (i : J<P)
    (s : b.Pairs S) (l : ℓ≠0) (g : b.Direction J ℓ) (act : b.Action P S (b.c ∘ ℓ)) :
    ¬Agrees S P J := by
  intro f
  obtain ⟨v,h,k⟩ := p.edge l
  obtain ⟨D,u,w⟩ := act
  have m : D (b.read (ℓ ×₃ (r ∘ v)) v)∉P := by
    intro e
    have a := p.zero _ e
    rw [u.val h p,p.vec] at a
    exact (norm_positive k).ne' a
  exact detect b.c j i (adjoin b.c q u.law u.stable w m f)
    (g.enough p i.le s l h k)

#print axioms axial
end
end Three.Symmetry.Gram.Coordinates
