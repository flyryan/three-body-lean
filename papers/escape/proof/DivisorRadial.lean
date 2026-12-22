import DivisorPole

/-! A simple pole forbids a rational root of the radial quadratic at every angular momentum. -/
namespace Three.Divisor
noncomputable section
open ZPlane ZPlane.Body Charted MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable [CharZero K] (M : P.Model ι.range)
include M


lemma tail_regular (h : Prime p) (n : (P.q 0)⁻¹∉ringAt ι P.cols h) (u : x∈ι.range) :
    rest P x∈cover (ringAt ι P.cols h) P.ρ := by
  let T := cover (ringAt ι P.cols h) P.ρ
  have m (v : K) (l : v∈ι.range) : v∈T := Branch.base _ _ (value ι _ h l)
  have v₈ : (8:K)∈ι.range := ⟨8,map_ofNat ι 8⟩
  have b (i : Fin 3) (l : i≠0) : P.κ i/P.ρ i∈T := by
    rw [div_eq_mul_inv]
    exact T.mul_mem (m _ (M.k i)) ((branch M h n).inv_root _ l)
  exact T.add_mem (T.pow_mem (m _ u) 2)
    (T.mul_mem (T.mul_mem (m _ v₈) (Branch.base _ _ (inertial h)))
      (T.add_mem (T.add_mem (m _ M.h) (b 1 (by decide))) (b 2 (by decide))))

theorem nonsquare (u : x∈ι.range) (y : K) :
    y*y≠x^2+4*P.inertia*P.speed := by
  obtain ⟨p,h,n⟩ := occurs M 0
  obtain ⟨σ,s⟩ := signs M
  obtain ⟨a,r⟩ := binary_ring M h s n
  obtain ⟨f,g,w⟩ := unit_residue M h n
  intro e
  apply a.pole (Branch.base _ _ g) w (Branch.base _ _ f)
    (tail_regular M h n u) (r y)
  rw [e,discriminant P (M.good.nr 0)]

theorem no_radial (u : x∈ι.range) (y : K) :
    P.inertia*y^2+x*y-P.speed≠0 := by
  intro e
  apply nonsquare M u (2*P.inertia*y+x)
  linear_combination 4*P.inertia*e

end
end Three.Divisor
