import LogPoleCover

/-! The cofactor of a polynomial in two velocities stays inside the coefficient ring. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {E : Type*} [Field E] {S : Subring E} {D : UV E → UV E}
  {u v x y a b t z : E} {p f : UV E}
open MvPolynomial


lemma chart_clear (a : u∈S) (k : ∀ x, Clears S u x) (p : UV E) :
    Clears (charts S) (C u) p := by
  let T := cleared (charts S) (chart_C a)
  change p∈T
  induction p using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨n,l⟩ := k x
    refine ⟨n,?_⟩
    rw [←map_pow,←map_mul]
    exact chart_C l
  | add p q i j => exact T.add_mem i j
  | mul_X p i h => exact T.mul_mem h (immediate (chart_X _ _))

lemma chart_stable (d : Law D)
    (k : ∀ x∈S, D (C x)∈charts S) (h : ∀ i, D (X i)∈charts S) :
    Stable (charts S) D :=
  fun _ j => (chart_contains (kept (charts S) d)
    (fun x l => ⟨chart_C l,k x l⟩) (fun i => ⟨chart_X _ _,h i⟩) j).2

theorem polynomial [IsNoetherianRing S] (d : Law D)
    (a : u∈S) (j : u≠0) (r : Reduced S u) (h : Multiple (charts S) (C u) (D (C u)))
    (k : ∀ x, Clears S u x) (s : Stable (charts S) D)
    (e : D p=f*p) (n : p≠0) : f∈charts S := by
  let _ := charts_noetherian S
  exact regular d s (chart_C a) (C_ne_zero.mpr j) (chart_reduced a j r) h
    (chart_clear a k p) e n (chart_clear a k f)

end
end Three.LogPole
