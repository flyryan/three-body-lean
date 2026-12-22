import LockStraight

namespace Three.Locked
noncomputable section
open Filter Topology
variable {f g : Curve} {x y u v p q d e : ℝ}

/-! Assemble the mixed derivative before accounting for length units. -/

def aa (h a b W : ℝ) := -2*a*b*(a+b)*(1+h^2)*W^2
def ab (a b W : ℝ) := a^2*b*W^2
def ac (a b W Z : ℝ) := -4*a^2*b*W*Z
def az (h a Z p q u v : ℝ) := 6*a^3*Z^2*(h*p+q)*(h*u+v)

def sheet (k z h a b W Z α β : ℝ) :=
  (-a*b*(a+b)/2*W^2*(2*(1+h^2))) * own k z α β +
  a^2*b*W^2 * bridge k z h (1-h^2) α β -
  a^2*b*W*Z * meeting k z h α β -
  a^3*Z^2 * sideSq k (z-h) (h*α+β)

lemma scale_body (s r h p q u v A B C Z k : ℝ) :
    body s r h p q u v (k*A) (k*B) (k*C) (k*Z)=k*body s r h p q u v A B C Z := by
  unfold body
  ring

variable {z r k h : ℝ} {j l : Curve}
namespace Mixed
variable (a : Mixed j 0 p u 0) (b : Mixed l 0 q v 0)
include a b

lemma sheet_jet (n : k≠0) (c : r=Locked.rho k z 1) (w : r≠0) (e : 0<k*(z-h))
    (m b₀ W Z : ℝ) :
    ∃ F, Mixed (fun t s=>sheet k z h m b₀ W Z (j t s) (l t s)) F 0 0
      (body z r h p q u v (aa h m b₀ W) (ab m b₀ W) (ac m b₀ W Z) (az h m Z p q u v)) := by
  have A:=(a.own_jet b n c w).scale (-m*b₀*(m+b₀)/2*W^2*(2*(1+h^2)))
  have B:=(a.bridge_jet b n c w h (1-h^2)).scale (m^2*b₀*W^2)
  have C:=(a.meeting_jet b n c w e).scale (m^2*b₀*W*Z)
  have T:=((a.radialArg b h).squared e).scale (m^3*Z^2)
  refine ⟨_,(((A.add B).sub C).sub T).values rfl ?_ ?_ ?_⟩
  · ring
  · ring
  · unfold body aa ab ac az
    ring

end Mixed

end
end Three.Locked
