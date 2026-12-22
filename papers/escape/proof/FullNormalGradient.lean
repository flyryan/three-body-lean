import PlaneRankFinal

/-! Evaluation of the position differential in an arbitrary direction. -/
namespace Three.FullNormal
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y R H C P N V₁ : Idx → E}
  {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {φ : Phase →+* E}


open MvPolynomial
variable {ψ : RealPhase.Data.Restriction.R →+* E} {f : RealPhase.Data.Restriction.R}

def test (ψ : RealPhase.Data.Restriction.R →+* E) (X : Idx → E) (f : RealPhase.Data.Restriction.R) :=
  ∑ i, X i*ψ (pderiv i f)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma form (ψ : RealPhase.Data.Restriction.R →+* E) (X : Idx → E) : Rule ψ (test ψ X) := by
  constructor
  · intro p q
    simp only [test,map_add,mul_add,Finset.sum_add_distrib]
  · intro p q
    simp only [test,pderiv_mul,map_add,map_mul,mul_add,Finset.sum_add_distrib,
      Finset.sum_mul,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma variable_test (ψ : RealPhase.Data.Restriction.R →+* E) (W : Idx → E) (i : Idx) :
    test ψ W (MvPolynomial.X i)=W i := by
  unfold test
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    rw [pderiv_X_of_ne (Ne.symm ne),map_zero,mul_zero]
  · simp

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma differentiate (d : Law D) (c : ∀ r : ℝ, D (ψ (MvPolynomial.C r))=0)
    (p : RealPhase.Data.Restriction.R) : D (ψ p)=test ψ (D ∘ ψ ∘ MvPolynomial.X) p := by
  have t := form ψ (D ∘ ψ ∘ MvPolynomial.X)
  induction p using MvPolynomial.induction_on with
  | C x => rw [c];simp [test]
  | add p q e f => rw [map_add,d.add,t.add,e,f]
  | mul_X p i e => rw [map_mul,prodD d,e,t.mul,variable_test];rfl

lemma tangent (w : Ruler.At m h ℓ S φ) (k : positionEquations S=Ideal.span {f}) :
    Moves (φ.comp sc) (φ ∘ position) W ↔ test (φ.comp embedQ) W f=0 := by
  let π := φ.comp embedQ
  have a : ∀ p, π p=0 ↔ f ∣ p := by
    rw [Tilt.proj_eq w.valid,←w.kernel] at k
    intro p
    change p∈Restriction.projection (RingHom.ker φ) ↔ _
    rw [k,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨D,d,rfl⟩
    have t := differentiate (ψ:=π) d.law d.fixed f
    rw [(a f).mpr (dvd_refl _),d.law.zero] at t
    exact t.symm
  intro i
  have e := kill a (form π W) i
  obtain ⟨D,d,l⟩ := (descend (form π W) e).total
  have j (p) : D (π p)=test π W p := l _ _ ⟨p,rfl,rfl⟩
  refine ⟨D,⟨d,fun r => (j (MvPolynomial.C r)).trans (by simp [test])⟩,?_⟩
  exact funext fun v => (j (MvPolynomial.X v)).trans (variable_test π W v)

end
end Three.FullNormal
