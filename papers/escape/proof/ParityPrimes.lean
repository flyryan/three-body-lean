import ParityFactor

/-! The matching binary denominator cancels. Every other finite pole is at most simple. -/
namespace Three.Parity
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses
variable {K : Type*} [Field K] {x y z : K} {i j : Fin 3} {σ : Fin 3 → K →+* K}
    {D : K → K} {T : Subring K} {P : Body K}
variable {k : Type*} [Field k] [CharZero K] {ι : k →+* K}
    (M : P.Model ι.range) (s : Branch.Roots M.cart P.ρ σ)
include M s
variable (l : Coefficient P ι.range x)
include l


lemma at_infinity (i : Fin 3) : component P σ i x∈Horizon.localAt P ι := by
  have a := Horizon.action M s
  have b : P.x*part σ i x∈Horizon.fieldAt P ι := by
    rw [←times _ _ (support M s _ M.inside.x)]
    have z := Horizon.at_infinity M l
    rw [mul_comm] at z
    exact kept (fun j _ m => Branch.signed_subset a j m) z i
  refine Branch.descend (I:=Finset.univ) a ?_ (invariant M s _ _)
  have k := (Horizon.fieldAt P ι).mul_mem (cover_root _ _ i) b
  rw [Horizon.radii,farRoots,mul_mul_mul_comm,inv_mul_cancel₀ M.good.xx,one_mul] at k
  exact k

variable {p : MvPolynomial (Fin 4) k} (h : Prime p)
include h

theorem bound (i : Fin 3) : P.table ι p*component P σ i x∈ringAt ι P.cols h := by
  have a := finite_signs M h s
  have v := (parameter M h).mem
  have y := in_cover M s a (below M h v) (all_finite M h l) i
  refine Branch.descend (I:=Finset.univ) a ?_ ?_
  · rw [component,mul_left_comm]
    exact (cover (ringAt ι P.cols h) P.ρ).mul_mem (cover_root _ _ i) y
  · intro j
    rw [map_mul,a.fix _ _ v,invariant M s _ _ j]

theorem at_side (v : (P.q i)⁻¹∉ringAt ι P.cols h) :
    component P σ i x∈ringAt ι P.cols h :=
  Branch.projected (finite_signs M h s) (Finset.mem_univ i)
    (in_cover M s (finite_signs M h s) (M.mem_q i) (at_binary M h l v) i)
    (invariant M s i x)

end
end Three.Parity
