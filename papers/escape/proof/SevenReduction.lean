import SevenReadings

/-! A real polynomial relation descends after normalizing one coefficient. -/
namespace Three.Seven
noncomputable section
open Symmetry RealPhase RealPhase.Data _root_.Three.SixField
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}
  {Q : Ideal Phase} {n : ℕ} {r : Snapshot}
  {ι : Type} {v : ι → Phase} {y : ι → ℝ}


open scoped Classical

variable {φ : Phase →+* ℝ} (x : Thin.fixed m h ℓ P) (w : measured m h ℓ v)
  (l : P≤RingHom.ker φ) (g : ∀ c, φ (sc c)=c)
  (a : AlgebraicIndependent (base m h ℓ) (φ ∘ v))
include x w l g a

lemma vanish (t : Finset (W ι)) (u : W ι → ℝ) (z : combination v t u∈P) :
    ∀ j∈t, u j=0 := by
  classical
  induction t using Finset.strongInductionOn generalizing u with
  | _ t ih =>
    intro i b
    by_contra n
    let c := fun j => u j/u i
    have e : c i=1 := div_self n
    have p : combination v t c∈P := scale i z
    by_cases y : ∀ j∈t, IsAlgebraic (base m h ℓ) (c j)
    · have j : φ (combination v t c)=0 := l p
      simp only [combination,value,Finsupp.prod,map_sum,map_mul,map_prod,map_pow,g] at j
      exact one_ne_zero (e.symm.trans (weights a t c y j i b))
    push Not at y
    obtain ⟨j,k,hj⟩ := y
    obtain ⟨δ,d,f⟩ := Parameter.choose _ hj
    obtain ⟨D,r⟩ := SixField.lift d.law (m:=m) (h:=h) (ℓ:=ℓ) f
    have u' := x _ _ _ d f r _ p
    rw [vary r (w _ _ _ d f r)] at u'
    have q : (δ ∘ c) i=0 := by rw [Function.comp_apply,e,d.law.one]
    have ne : j≠i := fun t => zero_ne_one ((t ▸ q : (δ ∘ c) j=0).symm.trans d.one)
    have v' := ih _ (Finset.erase_ssubset b) (δ ∘ c) (erase b q u') j (Finset.mem_erase.mpr ⟨ne,k⟩)
    exact zero_ne_one (v'.symm.trans d.one)

theorem free : Three.Radial.Free sc P v := by
  intro f z
  change MvPolynomial.eval₂ sc v f ∈ P at z
  rw [MvPolynomial.eval₂_eq] at z
  by_contra n
  obtain ⟨i,l'⟩ := MvPolynomial.support_nonempty.mpr n
  exact (MvPolynomial.mem_support_iff.mp l')
    (vanish x w l g a f.support (fun j => f.coeff j) z i l')

end
end Three.Seven
