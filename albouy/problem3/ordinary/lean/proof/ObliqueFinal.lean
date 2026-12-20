import ObliqueLeading

/-! The three equations in the independent slope field, with no reversal assumption. -/
namespace Three.Oblique
noncomputable section
open ZPlane ZPlane.Body Charted Polynomial ZPlane.UV
variable {K E : Type*} [Field K] [Field E] [CharZero K]
    {S : Subring K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
    {D : UV K → UV K} {w : K} (h : P.PlanarChart S φ q) (d : Newton P S w D)
include h d


theorem equations {p : UV K} {a e : K} (eq : D p=(c a+c e*P.wedge)*p)
    (low : 2≤(sky φ q.t p).natDegree) :
    ∃ g y k : E, g∈φ.range ∧ y∈φ.range ∧ k∈φ.range ∧ g≠0 ∧
      Leading (P.map (φ.comp C)) q (φ (C w)) (φ (C a)) (φ (C e))
        ((sky φ q.t p).natDegree:E) g y k := by
  let f := sky φ q.t p
  have m : f≠0 := by
    intro z
    change 2≤f.natDegree at low
    rw [z,natDegree_zero] at low
    omega
  have low' : 2≤f.natDegree := low
  obtain ⟨j,n⟩ : ∃ j, f.natDegree=j+2 := ⟨f.natDegree-2,(Nat.sub_add_cancel low').symm⟩
  have u := scaled h d p
  rw [eq,map_mul,map_add,map_mul,sky_c,sky_c,h.wedge_sky] at u
  refine ⟨f.coeff (j+2),f.coeff (j+1),f.coeff j,sky_mem φ h.mt p _,
    sky_mem φ h.mt p _,sky_mem φ h.mt p _,?_,?_⟩
  · rw [←n,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr m
  · have s := leading _ q _ u.symm h.tests.nt n
    have v : ((sky φ q.t p).natDegree:E)=(j:E)+2 := by
      change (f.natDegree:E)=_
      rw [n,Nat.cast_add,Nat.cast_ofNat]
    rw [v]
    exact s

end
end Three.Oblique
