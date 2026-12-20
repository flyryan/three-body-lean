import UmbilicPotential

/-! A motion whose size is constant cannot have a vertical direction
changing its shape velocity. -/
namespace Three.Umbilic
noncomputable section

variable {E : Type} [Field E] {c : ℝ →+* E} {F Z D : E → E} {x n v w : V E}
  {m : Model E}

lemma Sheet.parallel (s : Sheet c F Z x v w n) {q : V E}
    (a : q ⋆₃ v=0) (b : q ⋆₃ w=0) : q=(n ⋆₃ q) • n := by
  apply sub_eq_zero.mp
  apply perp_zero s.frame
  · rw [dot_sub,dot_comm v q,a,dot_mul,dot_comm v n,s.normal,mul_zero,sub_zero]
  · rw [dot_sub,dot_comm w q,b,dot_mul,dot_comm w n,s.normal',mul_zero,sub_zero]
  rw [dot_sub,dot_mul,s.unit,mul_one,sub_self]

namespace Model.Geometry
variable (g : m.Geometry c)
include g

lemma gradient : m.g 2=0 := by
  simp only [Model.g,total,Pi.add_apply,Pi.smul_apply,smul_eq_mul,g.flat,mul_zero,zero_add]

lemma dg (d : Delta c D) :
    D ∘ m.g=total (fun i => D (m.f i) • m.p i) := by
  simp only [Model.g,total,dif_add d.law,dif_smul d.law,g.lp _ _ d,smul_zero,add_zero]

variable [LinearOrder E] [IsStrictOrderedRing E] (p : m.Positive)
include p

lemma still (d : Delta c D) (j : D m.ρ=0) (b : m.g=0) : D ∘ m.x=0 := by
  have r := g.dg d
  rw [b,dif_zero d.law] at r
  have y := congrArg (· ⋆₃ (D ∘ m.x)) r.symm
  simp only [total,add_dot,mul_dot,zero_dot] at y
  have u := g.signs p d j 0
  have v := g.signs p d j 1
  have w := g.signs p d j 2
  have e := (add_eq_zero_iff_of_nonneg (add_nonneg u.1 v.1) w.1).mp y
  have k := (add_eq_zero_iff_of_nonneg u.1 v.1).mp e.1
  exact separated g.tri (g.flat 0) (g.flat 1) (g.split 0 1 (by decide)) (u.2 k.1) (v.2 k.2)
    (by rw [g.radius d.law,j,mul_zero])

theorem size_moves (f : m.Motion c F) (s : Sheet c F Z m.x m.v w n) : F m.ρ≠0 := by
  intro a
  have b := f.virial
  rw [a,f.time.law.zero] at b
  have eq : m.K=m.U := by linear_combination -b/2
  have k {D} (d : Delta c D) (t : D m.ρ=0) : m.g ⋆₃ (D ∘ m.x)=0 ∧ m.x ⋆₃ (D ∘ m.x)=0 := by
    have v := g.changeK d
    rw [eq] at v
    exact ⟨by rw [←g.dU p d t];linear_combination -2*v,by rw [g.radius d.law,t,mul_zero]⟩
  have z : bracket Z F m.ρ=0 := by
    rw [bracket,a,g.fixed_rho p s.move.law s.vert,s.time.law.zero,s.move.law.zero,sub_zero]
  have i := k f.time a
  have j := k (s.move.br s.time) z
  rw [s.speed] at i
  rw [s.side] at j
  have y := s.parallel i.1 j.1
  have t := congrFun (s.parallel i.2 j.2) 2
  have r := congrFun y 2
  rw [g.gradient,Pi.smul_apply,smul_eq_mul] at r
  rw [Pi.smul_apply,smul_eq_mul] at t
  have e := (mul_eq_zero.mp r.symm).resolve_right (right_ne_zero_of_mul (t.symm.trans_ne g.tri))
  rw [e,zero_smul] at y
  have u := g.still p f.time a y
  rw [f.speed] at u
  exact s.nv (by rw [u,zero_dot])

#print axioms size_moves
end Model.Geometry
end
end Three.Umbilic
