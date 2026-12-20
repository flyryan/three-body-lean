import SpinChartFinite

/-! There is no pole at infinity of the scaled linear coefficient. -/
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


theorem at_infinity (m : Far P B R q)
    (a : Branch.Parameter (cover R (farRoots P q)) q)
    (v : ∀ x, LogPole.Clears (cover R (farRoots P q)) q x)
    (r : UnitsAt R (farRoots P q)) :
    e*P.x∈cover R (farRoots P q) := by
  let E := FractionRing (UV K)
  let j := algebraMap (UV K) E
  have i : Function.Injective j := IsFractionRing.injective _ _
  have k := constant_velocity a v (Subring.one_mem _) i f.law
    (fun _ h => distant h f (m.weights r a M) a r m.recover m.generate) p₀ l
  simpa only [one_mul] using k.2

def above (P : Body K) (T : Subring K) :=
  (P.r≠0 ∧ P.r⁻¹∈T) ∨ (P.x≠0 ∧ P.x⁻¹∈T)

theorem ordinary_bound (m : Geometry P B R)
    (a : Branch.Parameter (cover R P.ρ) q)
    (v : ∀ x, LogPole.Clears (cover R P.ρ) q x)
    (k : q∈R) (r : UnitsAt R P.ρ) (z : above P (cover R P.ρ)) :
    q*e∈cover R P.ρ :=
  extract (finite_regular M f p₀ l m a v k r) z

theorem binary_bound (m : Geometry P B R) {i : Fin 3}
    (a : Branch.Parameter (cover R P.ρ) (P.ρ i))
    (v : ∀ x, LogPole.Clears (cover R P.ρ) (P.ρ i) x)
    (r : AtRoot R P.ρ i) (z : above P (cover R P.ρ)) :
    P.q i*e∈cover R P.ρ :=
  extract (finite_root M f p₀ l m a v r) z

end
end Three.Charted
