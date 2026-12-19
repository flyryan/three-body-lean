import StretchUpper

/-! Two independent translations give two strict prime drops. Equations unaffected by either translation survive. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {A : Type} [CommRing A] {P : Ideal A} {D F : A → A} {x y : A}


open Symmetry

lemma removePair (u : ℝ →+* A) (p : P.IsPrime) (d : Law D) (e : Law F)
    (a : x∈P) (b : y∈P) (n : D x∉P) (k : D y=0) (l : F y∉P) :
    ∃ Q : Ideal A, Q.IsPrime ∧ Q≤P ∧ Q.height+2≤P.height ∧
      ∀ f∈P, D f=0 → F f=0 → f∈Q := by
  have r := core_prime u d p
  have s := core_prime u e r
  have g : core e (core d P)<core d P :=
    proper_core e (core_fixed d k b) (fun z => l (core_le _ _ z))
  refine ⟨_,s,(core_le _ _).trans (core_le _ _),?_,fun _ m i j =>
    core_fixed e j (core_fixed d i m)⟩
  rw [show (2:ℕ∞)=1+1 by norm_num,←add_assoc]
  exact (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime g) _).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime (proper_core d a n))

lemma realOut (u : ℝ →+* A) (p : P.IsPrime) {x : ℝ} (n : x≠0) : u x∉P := by
  intro b
  exact p.one_notMem (by
    have l := P.mul_mem_left (u x⁻¹) b
    rwa [←map_mul,inv_mul_cancel₀ n,map_one] at l)

lemma indices (i : Fin 3) : ∃ a b : Fin 3, a≠i ∧ b≠i ∧ a≠b := by
  fin_cases i
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  exact ⟨0,1,by decide,by decide,by decide⟩

end
end Three.Stretch
