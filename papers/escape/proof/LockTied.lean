import LockInverse

namespace Three.Locked
noncomputable section
open Filter Topology
variable {f g : Curve} {x y u v p q d e : ℝ}

/-! Derivatives of the inverse tied radius. The letter r denotes the
signed value chosen by the physical scaling. -/

def radius (k z α β : ℝ) := rho k (z+α) (1+β)
def cord (k z α β : ℝ) := (radius k z α β)⁻¹

def ico (h T K R : ℝ) := -h*K⁻¹ + (1+h*(T*K⁻¹))*R⁻¹
def isi (h T K R : ℝ) := K⁻¹+(h-T*K⁻¹)*R⁻¹

def lateral (k z h α β : ℝ) := ico h (z+α) (1+β) (radius k z α β)
def vertical (k z h α β : ℝ) := isi h (z+α) (1+β) (radius k z α β)
def unitSq (k z α β : ℝ) :=
  ((1+β)⁻¹)^2-((z+α)*((1+β)⁻¹)^2)*cord k z α β

namespace Mixed

lemma shift (a : Mixed f 0 p u 0) (x : ℝ) :
    Mixed (fun t s=>x+f t s) x p u 0 := by simpa only [add_zero,zero_add] using (constant x).add a

lemma opposite (a : Mixed f 0 p u 0) :
    Mixed (fun t s=> -f t s) 0 (-p) (-u) 0 := by simpa only [neg_zero] using a.neg

lemma unity (a : Mixed f 0 p u 0) :
    Mixed (fun t s=>(1+f t s)⁻¹) 1 (-p) (-u) (2*p*u) := by
  simpa using (a.shift 1).inv one_ne_zero

end Mixed

variable {z r k h : ℝ} {j l : Curve}
namespace Mixed
variable (a : Mixed j 0 p u 0) (b : Mixed l 0 q v 0)
include a b

lemma tied (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0) :
    Mixed (fun t s=>cord k z (j t s) (l t s)) r⁻¹
      (-(z*p+q)/r^3) (-(z*u+v)/r^3)
      (-(p*u+q*v)/r^3+3*(z*p+q)*(z*u+v)/r^5) := by
  simpa only [one_mul] using!
    Mixed.recip w (Mixed.rho n c w (a.shift z) (b.shift 1))

lemma back (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0) :
    Mixed (fun t s=>cord k z (-j t s) (-l t s)) r⁻¹
      ((z*p+q)/r^3) ((z*u+v)/r^3)
      (-(p*u+q*v)/r^3+3*(z*p+q)*(z*u+v)/r^5) := by
  refine (a.opposite.tied b.opposite n c w).values rfl ?_ ?_ ?_ <;> ring

lemma coeff (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0)
    (g₀ : Mixed g x y d e) :
    Mixed (fun t s=>g t s * cord k z (j t s) (l t s)) (x*r⁻¹)
      (y*r⁻¹-x*(z*p+q)/r^3) (d*r⁻¹-x*(z*u+v)/r^3)
      (leaf z r p q u v x y d e) := by
  refine (g₀.mul (a.tied b n c w)).values rfl ?_ ?_ ?_ <;>
    try unfold leaf part
  all_goals ring

lemma moment (z : ℝ) :
    Mixed (fun t s=>(z+j t s)*(1+l t s)⁻¹) z (p-z*q) (u-z*v)
      (2*z*q*v-p*v-q*u) := by
  refine ((a.shift z).mul b.unity).values ?_ ?_ ?_ ?_ <;> ring

lemma lateral_jet (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0) (h : ℝ) :
    Mixed (fun t s=>lateral k z h (j t s) (l t s)) (-h+(1+h*z)/r)
      (h*q+h*(p-z*q)/r-(1+h*z)*(z*p+q)/r^3)
      (h*v+h*(u-z*v)/r-(1+h*z)*(z*u+v)/r^3)
      (-2*h*q*v+east z r h p q u v) := by
  have f:=((constant 1).add ((a.moment b z).scale h))
  have t:=(b.unity.scale (-h)).add (a.coeff b n c w f)
  refine t.values ?_ ?_ ?_ ?_ <;> try simp only [east,zero_add]
  all_goals ring

lemma vertical_jet (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0) (h : ℝ) :
    Mixed (fun t s=>vertical k z h (j t s) (l t s)) (1+(h-z)/r)
      (-q+north z r h p q) (-v+north z r h u v)
      (2*q*v+leaf z r p q u v (h-z) (0-(p-z*q)) (0-(u-z*v))
        (0-(2*z*q*v-p*v-q*u))) := by
  have f:=(constant h).sub (a.moment b z)
  refine (b.unity.add (a.coeff b n c w f)).values ?_ ?_ ?_ rfl <;> try unfold north
  all_goals ring

end Mixed

end
end Three.Locked
