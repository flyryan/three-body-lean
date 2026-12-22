import LockSelf

namespace Three.Locked
noncomputable section
open Filter Topology
variable {f g : Curve} {x y u v p q d e : ℝ}

/-! Splitting the product of the two equal-speed impulses before
differentiation. Both odd terms use the same signed root at zero. -/

def modPair (β : ℝ) := (1+β)⁻¹*(1+ -β)⁻¹

def single (k z h C α β : ℝ) :=
  (-2*h*(1+β)⁻¹+C*((z+ -α)*modPair β))*cord k z (-α) (-β)

def both (k z h C α β : ℝ) :=
  (C+(4*h*(z-α*β)-C*(z^2-α^2))*modPair β)*
    (cord k z α β*cord k z (-α) (-β))

def bridge (k z h C α β : ℝ) :=
  both k z h C α β+
    (-C*modPair β+(single k z h C α β+single k z h C (-α) (-β)))

lemma Mixed.modulus (a : Mixed f 0 p u 0) :
    Mixed (fun t s=>modPair (f t s)) 1 0 0 (2*p*u) := by
  refine (a.unity.mul a.opposite.unity).values ?_ ?_ ?_ ?_ <;> ring

variable {z r k h : ℝ} {j l : Curve}
namespace Mixed
variable (a : Mixed j 0 p u 0) (b : Mixed l 0 q v 0)
include a b

lemma middlePair (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0) (h C : ℝ) :
    Mixed (fun t s=>both k z h C (j t s) (l t s)) (grid z C h*(1/(z^2+1))) 0 0
      (mix z C h (p*u) (q*v) (p*v+q*u)) := by
  have N : Mixed (fun t s=>C+
        (4*h*(z-j t s*l t s)-C*(z^2-(j t s)^2))*modPair (l t s))
      (grid z C h) 0 0 (2*C*(p*u-z^2*(q*v))+4*h*(2*z*(q*v)-(p*v+q*u))) := by
    have F:=(((constant z).sub (a.mul b)).scale (4*h)).sub (((constant (z^2)).sub a.sqr).scale C)
    refine ((constant C).add (F.mul b.modulus)).values ?_ ?_ ?_ ?_ <;>
      simp [grid] <;> ring
  refine (N.mul (a.squarePair b n c w)).values rfl ?_ ?_ ?_
  · ring
  · ring
  · unfold mix
    ring

lemma oddPair (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0) (h C : ℝ) :
    Mixed (fun t s=>single k z h C (j t s) (l t s)) ((C*z-2*h)*r⁻¹)
      ((2*h*q-C*p)*r⁻¹+(C*z-2*h)*(z*p+q)/r^3)
      ((2*h*v-C*u)*r⁻¹+(C*z-2*h)*(z*u+v)/r^3)
      (leaf z r (-p) (-q) (-u) (-v) (C*z-2*h)
        (2*h*q-C*p) (2*h*v-C*u) (2*(C*z-2*h)*q*v)) := by
  have N : Mixed (fun t s => -2*h*(1+l t s)⁻¹+C*((z+ -j t s)*modPair (l t s)))
      (C*z-2*h) (2*h*q-C*p) (2*h*v-C*u) (2*(C*z-2*h)*q*v) := by
    refine ((b.unity.scale (-2*h)).add
      (((a.opposite.shift z).mul b.modulus).scale C)).values ?_ ?_ ?_ ?_ <;> ring
  refine (a.opposite.coeff b.opposite n c w N).values rfl ?_ ?_ rfl <;> ring

lemma bridge_jet (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0) (h C : ℝ) :
    Mixed (fun t s=>bridge k z h C (j t s) (l t s))
      (grid z C h*(1/(z^2+1))+(-C+2*(C*z-2*h)*r⁻¹)) 0 0
      (dual z r h C p q u v) := by
  have w₁:=(a.oddPair b n c w h C).add (a.opposite.oddPair b.opposite n c w h C)
  refine ((a.middlePair b n c w h C).add
    ((b.modulus.scale (-C)).add w₁)).values ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · unfold dual leaf part
    ring

end Mixed

end
end Three.Locked
