import TransverseQuadratic

/-! A constant-slope line preserves the Cartesian polynomial ring and acts locally nilpotently. -/
namespace Three.Transverse
noncomputable section
open ZPlane ZPlane.Body
variable {K k : Type*} [Field K] [Field k] {ι : k →+* K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {D A B F : K → K}
    {x r y d z u : K}
variable {S : Subring K} {a c f : K}


open MvPolynomial

lemma table_le {T : Subring K} (s : ι.range≤T)
    (m : ∀ i, P.cols i∈T) : (P.table ι).range≤T := by
  rintro _ ⟨v,rfl⟩
  unfold table
  induction v using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C];exact s ⟨a,rfl⟩
  | add p q hp hq => rw [map_add];exact T.add_mem hp hq
  | mul_X p i hp => rw [map_mul,eval₂Hom_X'];exact T.mul_mem hp (m i)

lemma constants (P : Body K) (ι : k →+* K) : ι.range≤(P.table ι).range := by
  rintro _ ⟨v,rfl⟩
  exact ⟨C v,eval₂Hom_C _ _ v⟩

lemma cols (P : Body K) (ι : k →+* K) (i : Fin 4) : P.cols i∈(P.table ι).range :=
  ⟨X i,eval₂Hom_X' _ _ i⟩

variable (l : P.Ray z D) (b : ∀ v∈ι.range, D v=0)
include l b

lemma preserves (v : z∈ι.range) : ∀ a∈(P.table ι).range, D a∈(P.table ι).range := by
  let R := (P.table ι).range
  have s := constants P ι
  have w := s v
  have t : P.t z∈R := R.sub_mem (cols P ι 1) (R.mul_mem w (cols P ι 0))
  have u : P.s z∈R := R.add_mem (cols P ι 2) (R.mul_mem w (cols P ι 3))
  have g : R≤kept R l.law := by
    apply table_le
    · intro a m
      exact ⟨s m,by rw [b a m];exact R.zero_mem⟩
    intro i
    refine ⟨cols P ι i,?_⟩
    fin_cases i
    · exact l.dx.symm ▸ t
    · exact l.dr.symm ▸ R.mul_mem w t
    · exact l.dy.symm ▸ R.mul_mem (R.neg_mem w) u
    · exact l.dd.symm ▸ u
  exact fun a e => (g e).2

lemma finite_polynomial : (P.table ι).range≤finite l.law := by
  apply table_le
  · intro a m
    exact finite.affine l.law (b a m) l.law.zero
  intro i
  fin_cases i
  · exact finite.affine l.law l.dx l.dt
  · exact finite.affine l.law l.dr (by rw [prodD l.law,l.dz,l.dt];ring)
  · exact finite.affine l.law l.dy (by rw [prodD l.law,l.law.neg,l.dz,l.ds];ring)
  · exact finite.affine l.law l.dd l.ds

end
end Three.Transverse
