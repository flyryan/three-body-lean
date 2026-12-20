import DivisorRadial

/-! A uniform simple-pole bound at every finite prime of the four Cartesian coordinates. -/
namespace Three.Divisor
noncomputable section
open ZPlane ZPlane.Body Charted MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}


def Coefficient (P : Body K) (B : Subring K) (e : K) : Prop :=
  ∃ (D : UV K → UV K) (w : K) (f : UV K) (a : K), Newton P B w D ∧ f≠0 ∧
    D f=(UV.c a+UV.c e*P.wedge)*f

variable [CharZero K] (M : P.Model ι.range) (h : Prime p) (l : Coefficient P ι.range x)
include M h

lemma above_cover : above P (cover (ringAt ι P.cols h) P.ρ) :=
  (above_xy M h).imp (fun k => ⟨k.1,Branch.base _ _ k.2⟩)
    (fun k => ⟨k.1,Branch.base _ _ k.2⟩)

include l

theorem at_binary (n : (P.q i)⁻¹∉ringAt ι P.cols h) :
    P.q i*x∈cover (ringAt ι P.cols h) P.ρ := by
  obtain ⟨σ,s⟩ := signs M
  obtain ⟨a,v⟩ := binary_ring M h s n
  obtain ⟨D,w,f,b,d,k,g⟩ := l
  exact binary_bound M.toConstants d k g (geometry M h) a v (branch M h n) (above_cover M h)

theorem all_finite : P.table ι p*x∈cover (ringAt ι P.cols h) P.ρ := by
  by_cases u : ∀ i, (P.q i)⁻¹∈ringAt ι P.cols h
  · have r : UnitsAt (ringAt ι P.cols h) P.ρ := ⟨side M h,M.good.nr,u⟩
    obtain ⟨σ,s⟩ := signs M
    obtain ⟨a,v⟩ := ordinary_ring M h s r
    obtain ⟨D,w,f,b,d,k,g⟩ := l
    exact ordinary_bound M.toConstants d k g (geometry M h) a v (parameter M h).mem r
      (above_cover M h)
  · push Not at u
    obtain ⟨i,n⟩ := u
    exact (simple M h n).down (Branch.base _ _) (at_binary M h l n)

end
end Three.Divisor
