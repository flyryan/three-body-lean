import RulerKepler

/-! With one fixed ratio the energy identity fixes the magnitude of the first relative velocity at each position. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : ℝ}


def sumK (m : Data) (u : Point) :=
  m.m₁*m.m₂*(x u ⋆₃ x u)+m.m₂*m.m₃*(y u ⋆₃ y u)+m.m₁*m.m₃*((x u+y u) ⋆₃ (x u+y u))

lemma kinetic_all (m : Data) (v : Triple) :
    sumK m v.pair=2*m.mass*m.kinetic v-
      (m.m₁ • v.a+m.m₂ • v.b+m.m₃ • v.c) ⋆₃ (m.m₁ • v.a+m.m₂ • v.b+m.m₃ • v.c) := by
  have a : x v.pair=v.b-v.a := rfl
  have b : y v.pair=v.c-v.b := rfl
  have c : x v.pair+y v.pair=v.c-v.a := by rw [a,b];abel
  rw [sumK,c,a,b]
  simp only [Data.mass,Data.kinetic,sub_dot,dot_sub,add_dot,dot_add,dot_mul,mul_dot]
  ring

lemma kinetic (m : Data) {v : Triple} (z : m.Centered v)
    (a : y v.pair=t • x v.pair) :
    weight m t*(x v.pair ⋆₃ x v.pair)=2*m.mass*m.kinetic v := by
  have b := kinetic_all m v
  unfold Centered at z
  rw [z,zero_dot,sub_zero,sumK,a,show x v.pair+t • x v.pair=(1+t) • x v.pair
    by rw [add_smul,one_smul],mul_dot,dot_mul,mul_dot,dot_mul] at b
  rw [←b,weight]
  ring

lemma same_speed {q v w : Triple} (a : (q,v)∈m.shell h ℓ) (b : (q,w)∈m.shell h ℓ)
    (u : Alike m (q,v) t) (z : Alike m (q,w) t) :
    x v.pair ⋆₃ x v.pair=x w.pair ⋆₃ x w.pair := by
  have j : m.kinetic v=m.kinetic w := sub_left_inj.mp (show
    m.kinetic v-m.potential q=m.kinetic w-m.potential q from a.2.1.trans b.2.1.symm)
  apply mul_left_cancel₀ (weight_pos m t).ne'
  rw [kinetic m a.1.2.2 u.vel,kinetic m b.1.2.2 z.vel,j]

end
end Three.Ruler
