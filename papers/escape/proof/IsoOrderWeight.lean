import IsoOrderProduct

/-! The two pole-cleared derivative factors have especially simple leading values. -/
namespace Three.IsoOrder
noncomputable section
open Symmetry
variable {R K : Type*} [CommRing R] [Field K] {D : R → R} {φ : R →+* K}
  {n m : ℕ} {x y : R} {a b : K}


def weight (D : R → R) (w k x : R) := w*D x-k*D w*x

lemma weighted {w : R} (d : Law D) (p : φ w=0) (q : φ (D w)=1)
    (u : Lead D φ (n+1) x a) (k : R) :
    Lead D φ (n+1) (weight D w k x) (((n:K)+1-φ k)*a) := by
  have t : Lead D φ 1 w 1:=by simp [Lead,p,q]
  have y:=t.mul d u.diff
  rw [Nat.one_add] at y
  have v:=y.sub d (u.left d (k*D w))
  unfold weight
  convert v using 1
  rw [map_mul,q]
  ring

def obstruction (w c κ N U V g : R) :=
  -6*(N*V)+15*U^2-24*(N*U)+(8*(1+κ)*g+(16*c+4)*w^2)*N^2

lemma fourth {w c κ : R} (d : Law D) (p : φ w=0) (q : φ (D w)=1)
    (k : Lead D φ 2 x a) :
    let U:=weight D w 2 x
    let V:=weight D w 3 U
    Lead D φ 4 (obstruction w c κ x U V (D w)) (8*(1+φ κ)*a^2) := by
  intro U V
  have j : Lead D φ 2 U 0:=by
    have v:=weighted (n:=1) d p q k 2
    norm_num [map_ofNat] at v
    exact v
  have l : Lead D φ 2 V 0:=by
    have v:=weighted (n:=1) d p q j 3
    norm_num at v
    exact v
  have r:=(k.mul d l).left d (-6)
  have s:=(j.pow d 2).left d 15
  have t:=(k.mul d j).left d 24
  have y:=(k.pow d 2).left d (8*(1+κ)*D w+(16*c+4)*w^2)
  have f:=((r.add d s).sub d t).add d y
  unfold obstruction
  convert f using 1
  simp [p,q,map_ofNat]

end
end Three.IsoOrder
