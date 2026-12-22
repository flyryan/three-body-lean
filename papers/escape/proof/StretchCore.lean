import StretchComplete

/-! A scalar homogeneous differential relation with a denominator nonzero at the seed propagates through the entire algebraic hull. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic


open Symmetry
variable {A : Type} [CommRing A] {D : A → A} {P : Ideal A} {a b f : A}

lemma transport (u : ℝ →+* A) (d : Law D) (p : P.IsPrime) (n : a∉P) (k : f∈P)
    (r : a*D f-b*f∈core d P) : f∈core d P := by
  let E := fun x => a*D x
  have e : Law E := d.scale a
  have h : core d P ≤core e P :=
    maximal e (core_le _ _) (fun g z => (core d P).mul_mem_left a (core_stable d P g z))
  have c : f∈core e P := by
    suffices ∀ (i : ℕ) (x : A), E^[i] (x*f)∈P from fun i => by
      simpa only [one_mul] using this i 1
    intro i
    induction i with
    | zero => exact fun x => P.mul_mem_left x k
    | succ i ih =>
      intro x
      rw [Function.iterate_succ_apply,prodD e]
      have l : E x*f+x*E f=(E x+x*b)*f+x*(a*D f-b*f) := by
        dsimp [E];ring
      rw [l,add_iter e]
      exact P.add_mem (ih _) ((core e P).mul_mem_left x (h r) i)
  have g := core_prime u e p
  have t : Maintains D (core e P) := fun x y =>
    (g.mem_or_mem (show a*D x∈core e P from core_stable e P x y)).resolve_left
      (fun z => n (core_le _ _ z))
  exact maximal d (core_le _ _) t c

end
end Three.Stretch
