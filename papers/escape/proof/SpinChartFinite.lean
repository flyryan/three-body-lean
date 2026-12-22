import SpinChartRegularized

/-! Cofactor bounds at ordinary primes and simple binary divisors. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}
variable {R T : Subring K} {v₀ : Fin 4 → K}
variable {G : UV K →+* F} {q c₀ : K} {ρ : Fin 3 → K}
variable [CharZero K] (M : P.Constants B) (f : Newton P B w D)
    (p₀ : p≠0) (l : D p=(c u+c e*P.wedge)*p)
include M f p₀ l


theorem finite_regular (m : Geometry P B R)
    (a : Branch.Parameter (cover R P.ρ) q)
    (v : ∀ x, LogPole.Clears (cover R P.ρ) q x)
    (k : q∈R) (r : UnitsAt R P.ρ) :
    q*e*P.r∈cover R P.ρ ∧ q*e*P.x∈cover R P.ρ := by
  let E := FractionRing (UV K)
  let j := algebraMap (UV K) E
  have i : Function.Injective j := IsFractionRing.injective _ _
  exact constant_velocity a v a.mem i f.law
    (fun _ h => ordinary h f (m.weights r a M) m.generate a k r) p₀ l

theorem finite_root (m : Geometry P B R) {i : Fin 3}
    (a : Branch.Parameter (cover R P.ρ) (P.ρ i))
    (v : ∀ x, LogPole.Clears (cover R P.ρ) (P.ρ i) x)
    (r : AtRoot R P.ρ i) :
    P.ρ i*P.ρ i*e*P.r∈cover R P.ρ ∧ P.ρ i*P.ρ i*e*P.x∈cover R P.ρ := by
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  obtain ⟨t,j⟩ := IsAlgClosed.exists_pow_nat_eq (ι (P.ρ i)) (show 0<2 by decide)
  rw [pow_two] at j
  let g := algebraMap (UV L) (FractionRing (UV L))
  have b : Function.Injective g := IsFractionRing.injective _ _
  exact divide_velocity a v j b f.law
    (fun _ h => binary h f m.generate a v r j (m.collision M a v r j)) p₀ l

end
end Three.Charted
