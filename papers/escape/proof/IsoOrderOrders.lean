import IsoOrderResidue

/-! The cleared identity fails at the tenth derivative for either value of 1+4c. -/
namespace Three.IsoOrder
noncomputable section
open Symmetry
variable {R K : Type*} [CommRing R] [Field K] {D : R → R} {φ : R →+* K}
  {n m : ℕ} {x y : R} {a b : K}


lemma mismatch [CharZero K] {w c κ : R} (d : Law D) (p : φ w=0)
    (q : φ (D w)=1) (h : φ (1+κ)≠0) (u : Lead D φ 2 x a) (l : a≠0)
    (e : balance D w c κ x) : False := by
  have t : Lead D φ 1 w 1:=by simp [Lead,p,q]
  have f : Lead D φ 4 (force D w c κ x) (8*(1+φ κ)*a^2) := fourth d p q u
  have r : Lead D φ 10 _ _:=((t.pow d 2).mul d (f.pow d 2)).left d 4
  have g : Lead D φ 10 (x^7) 0 := (u.pow d 7).below (by decide)
  have b:=g.left d ((1+4*c)^2)
  unfold balance at e
  rw [e,mul_zero] at b
  have j:=r.unique b
  rw [map_ofNat,one_pow,one_mul] at j
  rw [map_add,map_one] at h
  exact (mul_ne_zero (by norm_num : (4:K)≠0)
    (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num : (8:K)≠0) h) (pow_ne_zero 2 l)))) j

end
end Three.IsoOrder
