import SpinChartPosition

/-! Generate the local coefficient ring by four coordinates and allowed inverses. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}
variable {R T : Subring K} {v₀ : Fin 4 → K}


def Source (B : Subring K) (v₀ : Fin 4 → K) (R : Subring K) : Prop :=
  ∀ T : Subring K, B≤T → (∀ i, v₀ i∈T) →
    (∀ x, x≠0 → x⁻¹∈R → x∈T → x⁻¹∈T) → R≤T

lemma prime_source {k : Type*} [Field k] {j : k →+* K}
    {p : MvPolynomial (Fin 4) k}
    (n : Function.Injective (MvPolynomial.eval₂Hom j v₀)) (q : Prime p) :
    Source j.range v₀ (Locus.atPrime (MvPolynomial.eval₂Hom j v₀) q) := by
  intro A k r t
  have m (x) : MvPolynomial.eval₂Hom j v₀ x∈A := by
    induction x using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.eval₂Hom_C];exact k ⟨a,rfl⟩
    | add x y a b => rw [map_add];exact A.add_mem a b
    | mul_X x i e => rw [map_mul,MvPolynomial.eval₂Hom_X'];exact A.mul_mem e (r i)
  exact Locus.atPrime_le n q m (fun b l => t _ (Locus.nz n l) (Locus.inverse n q l) (m b))

abbrev tested (ι : K →+* L) (g : UV L →+* F) (S : Subring L) (z : L)
    (k : Law δ) := Locus.order (point ι g) (target g S) (pos g z) k

lemma Source.test (m : Source B v₀ R) (h : Lift ι b d g D δ) (f : Newton P B w D)
    (k : ∀ x∈R, ι x∈S) (r : ∀ x∈B, ι x∈S)
    (l : ∀ i, v₀ i∈tested ι g S z h.law) : R≤tested ι g S z h.law := by
  refine m _ ?_ l ?_
  · intro x j
    exact ⟨old _ (r x j),0,Subring.zero_mem _,by rw [constant h f j,mul_zero]⟩
  · exact fun x n i b => Locus.order_inverse h.law n b (old g (k _ i))

end
end Three.Charted
