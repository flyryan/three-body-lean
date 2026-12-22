import LockTied

namespace Three.Locked
noncomputable section
open Filter Topology
variable {f g : Curve} {x y u v p q d e : ℝ}

/-! The sum of squared norms of the two tied impulses, with
their constant common factor removed. -/

def own (k z α β : ℝ) :=
  unitSq k z α β + unitSq k z (-α) (-β)

variable {z r k h : ℝ} {j l : Curve}
namespace Mixed
variable (a : Mixed j 0 p u 0) (b : Mixed l 0 q v 0)
include a b

lemma unit (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0) :
    Mixed (fun t s=>unitSq k z (j t s) (l t s))
      (1-z*r⁻¹)
      (-2*q-((p-2*z*q)*r⁻¹-z*(z*p+q)/r^3))
      (-2*v-((u-2*z*v)*r⁻¹-z*(z*u+v)/r^3))
      (same z r p q u v) := by
  have S : Mixed (fun t s=>((1+l t s)⁻¹)^2) 1 (-2*q) (-2*v) (6*q*v) := by
    refine (b.unity.sqr).values ?_ ?_ ?_ ?_ <;> ring
  have T : Mixed (fun t s=>(z+j t s)*((1+l t s)⁻¹)^2) z (p-2*z*q) (u-2*z*v)
      (-2*(p*v+q*u)+6*z*q*v) := by
    refine ((a.shift z).mul S).values ?_ ?_ ?_ ?_ <;> ring
  exact S.sub (a.coeff b n c w T)

lemma own_jet (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0) :
    Mixed (fun t s=>own k z (j t s) (l t s))
      (2*(1-z*r⁻¹)) 0 0 (2*same z r p q u v) := by
  refine ((a.unit b n c w).add (a.opposite.unit b.opposite n c w)).values ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · unfold same leaf part
    ring

lemma squarePair (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0) :
    Mixed (fun t s=>cord k z (j t s) (l t s)*cord k z (-j t s) (-l t s))
      (1/(z^2+1)) 0 0
      (-2*(p*u+q*v)/(z^2+1)^2 +
        4*(z*p+q)*(z*u+v)/(z^2+1)^3) := by
  have d : r^2=z^2+1 := by rw [c,rho_sq _ _ n,one_pow]
  refine ((a.tied b n c w).mul (a.back b n c w)).values ?_ ?_ ?_ ?_
  · rw [←d];ring
  · ring
  · ring
  · rw [←d]
    ring

end Mixed

end
end Three.Locked
