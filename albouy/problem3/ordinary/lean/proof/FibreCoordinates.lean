import FibreTransfer

/-! Generic positions realize all six Cartesian differential
directions, and the Gram determinant is nonzero there. -/
namespace Three.RealPhase.Fibre
noncomputable section
open MvPolynomial Data Data.Restriction
variable {E : Type} [Field E] {φ : Phase →+* E}

abbrev scalar (φ : Phase →+* E) := φ.comp sc
abbrev first (φ : Phase →+* E) : V E := φ ∘ edgeP .x
abbrev second (φ : Phase →+* E) : V E := φ ∘ edgeP .y
abbrev speed₁ (φ : Phase →+* E) : V E := φ ∘ edgeV .x
abbrev speed₂ (φ : Phase →+* E) : V E := φ ∘ edgeV .y

lemma inject (h : Horizontal (RingHom.ker φ)) : Function.Injective (φ.comp embedQ) := by
  intro a b t
  by_contra n
  have k : pos (a-b)≠0 := fun e => sub_ne_zero.mpr n (pos_inj (show
    positions (a-b)=positions 0 by rw [map_zero];exact congrArg Subtype.val e))
  exact h _ k (RingHom.mem_ker.mpr (show (φ.comp embedQ) (a-b)=0 by
    rw [map_sub,t,sub_self]))

lemma gram (h : Horizontal (RingHom.ker φ)) :
    (first φ ×₃ second φ) ⋆₃ (first φ ×₃ second φ)≠0 := by
  let π := φ.comp embedQ
  have e : (first φ ×₃ second φ) ⋆₃ (first φ ×₃ second φ)=
      π ((Xd ×₃ Yd) ⋆₃ (Xd ×₃ Yd)) := by rw [map_dot,map_cross];rfl
  rw [e]
  apply (map_ne_zero_iff π (inject h)).mpr
  intro r
  have q := congrArg (eval (pack (unit 0) (unit 1))) r
  simp [Xd,Yd,left,right,dot3,cross,pack,unit] at q

lemma vary [CharZero E] (h : Horizontal (RingHom.ker φ)) (x y : V E) :
    ∃ Z : E → E, Law Z ∧ (∀ r, Z (scalar φ r)=0) ∧ Z ∘ first φ=x ∧ Z ∘ second φ=y := by
  let π := φ.comp embedQ
  let D := fun (p : Poly ℝ) => ∑ i, pack x y i*π (pderiv i p)
  have d : Rule π D := by
    constructor
    · intro p q
      simp only [D,map_add,mul_add,Finset.sum_add_distrib]
    · intro p q
      simp only [D,pderiv_mul,map_add,map_mul,mul_add,Finset.sum_add_distrib,
        Finset.sum_mul,Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  have k (i) : D (X i)=pack x y i := by
    unfold D
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      rw [pderiv_X_of_ne (Ne.symm ne),map_zero,mul_zero]
    · simp
  obtain ⟨Z,z,w⟩ := ZPlane.extend_rule (inject h) d
  refine ⟨Z,z,?_,funext (fun i => (w _).trans (k (Sum.inl i))),
    funext (fun i => (w _).trans (k (Sum.inr i)))⟩
  intro r
  exact (w (C r)).trans (by simp [D])

lemma velocity_pair {Z : E → E} :
    (∀ i, Z (φ (velocity i))=0) ↔ Z ∘ speed₁ φ=0 ∧ Z ∘ speed₂ φ=0 := by
  refine ⟨fun a => ⟨funext fun i => a (Sum.inl i),funext fun i => a (Sum.inr i)⟩,?_⟩
  rintro ⟨a,b⟩ (i|i)
  · exact congrFun a i
  · exact congrFun b i

lemma fixes_pair {Z : E → E} (z : Law Z) :
    Fixes φ Z ↔ (∀ r, Z (scalar φ r)=0) ∧ Z ∘ first φ=0 ∧ Z ∘ second φ=0 := by
  rw [fixes_iff z]
  apply and_congr_right
  intro _
  refine ⟨fun a => ⟨funext fun i => a (Sum.inl i),funext fun i => a (Sum.inr i)⟩,?_⟩
  rintro ⟨a,b⟩ (i|i)
  · exact congrFun a i
  · exact congrFun b i

end
end Three.RealPhase.Fibre
