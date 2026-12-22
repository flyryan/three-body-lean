import TorqueWeights

/-! A scalar identity in the radius, the energy and the angular components has an isolated highest weight. -/
namespace Three.Torque
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round
variable {E : Type} [Field E] {D : E → E}
  {p q r i h z w v x b y a c t : E}


set_option maxHeartbeats 1200000 in
lemma isolate (d : Law D) (l : D c=0) (u : D r=0) (e : D h=0)
    (z : D i=2*i) (f : D p= -p) (m : D y=2*y) (b : r≠0) (q : i≠0) (t : y≠0)
    (k : 8*c*p*y-8*(3*c+i)*y*h+3*r*(c+i)^3*h=0) [CharZero E] :
    h=0 ∧ (c=0 ∨ p=0) := by
  have k₀ : 3*r*c^3*h+8*c*p*y+(9*r*c^2*i*h-24*c*y*h)+
      (9*r*c*i^2*h-8*i*y*h)+3*r*i^3*h=0 := by linear_combination k
  have d₃ : D 3=0 := by simpa using natural d 3
  have d₈ : D 8=0 := by simpa using natural d 8
  have d₉ : D 9=0 := by simpa using natural d 9
  have d₂ : D 24=0 := by simpa using natural d 24
  have g := first d (x:=3*r*c^3*h) (y:=8*c*p*y) (z:=9*r*c^2*i*h-24*c*y*h)
    (w:=9*r*c*i^2*h-8*i*y*h) (v:=3*r*i^3*h) (by
      simp only [prodD d,d₃,u,l,e,Umbilic.three d];ring)
    (by simp only [prodD d,d₈,l,f,m];ring)
    (by simp only [d.sub,prodD d,d₉,d₂,l,u,e,z,m,Umbilic.two d];ring)
    (by simp only [d.sub,prodD d,d₉,d₈,l,u,e,z,m,Umbilic.two d];ring)
    (by simp only [prodD d,d₃,u,z,e,Umbilic.three d];ring) k₀
  have a := (mul_eq_zero.mp g).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) b) (pow_ne_zero _ q))
  rw [a,mul_zero,mul_zero,sub_zero,add_zero] at k
  refine ⟨a,?_⟩
  by_contra! j
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) j.1) j.2) t k

end
end Three.Torque
