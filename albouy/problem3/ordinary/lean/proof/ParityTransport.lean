import ParityCharacter

/-! Projection respects a commuting derivative and extension of the field. -/
namespace Three.Parity
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses
variable {K : Type*} [Field K] {x y z : K} {i j l : Fin 3} {σ : Fin 3 → K →+* K}
    {D : K → K} {T : Subring K} {P : Body K}


lemma sieve_diff (d : Law D) (m : ∀ i, ∀ x, D (σ i x)=σ i (D x)) (i j : Fin 3) (x : K) :
    D (sieve σ i j x)=sieve σ i j (D x) := by
  unfold sieve
  split
  · rw [d.sub,m]
  · rw [d.add,m]

lemma diff (d : Law D) (m : ∀ i, ∀ x, D (σ i x)=σ i (D x)) (i : Fin 3) (x : K) :
    D (part σ i x)=part σ i (D x) := by simp only [part,sieve_diff d m]

lemma minus (σ : Fin 3 → K →+* K) (i : Fin 3) (x y : K) :
    part σ i (x-y)=part σ i x-part σ i y := by
  apply eq_sub_of_add_eq
  rw [←plus,sub_add_cancel]

variable {E : Type*} [Field E] {φ : K →+* E} {s : Fin 3 → E →+* E}
    (f : ∀ i, ∀ x, φ (σ i x)=s i (φ x))
include f

lemma sieve_map (i j : Fin 3) (x : K) :
    φ (sieve σ i j x)=sieve s i j (φ x) := by
  unfold sieve
  split
  · rw [map_sub,f]
  · rw [map_add,f]

lemma transport (i : Fin 3) (x : K) :
    φ (part σ i x)=part s i (φ x) := by simp only [part,sieve_map f]

end
end Three.Parity
