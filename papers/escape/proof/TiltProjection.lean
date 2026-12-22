import SweepFamilies

/-! The height of a prime's contraction to the six position coordinates
cannot exceed its height in the distance algebra. -/
namespace Three.RealPhase.Data.Tilt
noncomputable section
open MvPolynomial Restriction
variable {P : Ideal Phase}

abbrev split := sumAlgEquiv ℝ Idx Idx

def extend (J : Ideal R) : Ideal CartesianRing :=
  (J.map (C : R →+* Poly R)).comap split.toRingHom

lemma extends_prime (J : Ideal R) [J.IsPrime] : (extend J).IsPrime := by
  have t : (J.map (C : R →+* Poly R)).IsPrime := by
    rw [←Ideal.mk_ker (I:=J),←MvPolynomial.ker_map]
    exact RingHom.ker_isPrime _
  exact Ideal.comap_isPrime _ _

lemma recognizes (J : Ideal R) (f : R) : split.symm (C f)∈extend J ↔ f∈J := by
  change split (split.symm (C f))∈J.map C ↔ _
  rw [AlgEquiv.apply_symm_apply,mem_map_C_iff]
  constructor
  · intro t;simpa using t 0
  intro k d
  by_cases v : d=0
  · simpa [v] using k
  simp [coeff_C,Ne.symm v]

def lift (q : PrimeSpectrum R) : PrimeSpectrum CartesianRing :=
  ⟨extend q.asIdeal,extends_prime _⟩

lemma lift_strict : StrictMono lift := by
  intro q r h
  refine lt_of_le_not_ge (show extend q.asIdeal≤extend r.asIdeal from
    Ideal.comap_mono (Ideal.map_mono h.le)) ?_
  intro b
  apply h.not_ge
  change r.asIdeal≤q.asIdeal
  intro f w
  exact (recognizes q.asIdeal f).mp (b ((recognizes r.asIdeal f).mpr w))

lemma lift_le (P : Ideal Phase) : extend (projection P)≤P.comap cartIn := by
  intro f k
  change split f∈(projection P).map C at k
  change MvPolynomial.map pos (split f)∈P
  have a : (projection P).map (C : R →+* Poly R)≤P.comap (MvPolynomial.map pos) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro y g
    change MvPolynomial.map pos (C y)∈P
    rw [map_C]
    exact g
  exact a k

theorem height (p : P.IsPrime) : (projection P).height≤P.height := by
  have g : (projection P).IsPrime := Ideal.comap_isPrime _ _
  let q : PrimeSpectrum R := ⟨projection P,g⟩
  rw [←cart_height P]
  refine le_trans ?_ (Ideal.height_mono (lift_le P))
  rw [show (projection P).height=Order.height q from q.height_eq_orderHeight,
    show (extend (projection P)).height=Order.height (lift q) from (lift q).height_eq_orderHeight]
  exact Order.height_le_height_apply_of_strictMono _ lift_strict _

end
end Three.RealPhase.Data.Tilt
