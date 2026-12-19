import FibreConstants

/-! Orthogonal mass coordinates. The two edge displacements are
a X and c X + b R in terms of normalized Jacobi vectors X and R. -/
namespace Three.RealPhase.Fibre
noncomputable section
variable {E : Type} [Field E]

structure Mix (E : Type) [Field E] where
  a : E
  b : E
  c : E
  na : a≠0
  nb : b≠0

namespace Mix
variable (g : Mix E) {m : Data} {ι : ℝ →+* E}

structure Fits (m : Data) (ι : ℝ →+* E) : Prop where
  aa : g.a*g.a=ι (m.m₁⁻¹+m.m₂⁻¹)
  ac : g.a*g.c= -ι m.m₂⁻¹
  cc : g.c*g.c+g.b*g.b=ι (m.m₂⁻¹+m.m₃⁻¹)
  ra : g.a∈ι.range
  rb : g.b∈ι.range
  rc : g.c∈ι.range

theorem factor (m : Data) (ι : ℝ →+* E) : ∃ g : Mix E, g.Fits m ι := by
  let s := m.m₁⁻¹+m.m₂⁻¹
  let a := Real.sqrt s
  let b := Real.sqrt (m.det/s)
  let c := -m.m₂⁻¹/a
  have t : 0<s := add_pos (inv_pos.mpr m.h₁) (inv_pos.mpr m.h₂)
  have u : 0<m.det/s := div_pos m.det_pos t
  have na : a≠0 := (Real.sqrt_pos.mpr t).ne'
  have nb : b≠0 := (Real.sqrt_pos.mpr u).ne'
  have x : a*a=s := by rw [←sq];exact Real.sq_sqrt t.le
  have y : a*c= -m.m₂⁻¹ := by unfold c;field_simp
  have z : c*c+b*b=m.m₂⁻¹+m.m₃⁻¹ := by
    apply mul_left_cancel₀ t.ne'
    rw [mul_add,show b*b=m.det/s from (sq b).symm.trans (Real.sq_sqrt u.le),
      mul_div_cancel₀ _ t.ne',←x,show a*a*(c*c)=(a*c)*(a*c) by ring,y,x]
    unfold s Data.det
    ring
  let g : Mix E := ⟨ι a,ι b,ι c,(map_ne_zero_iff ι ι.injective).mpr na,
      (map_ne_zero_iff ι ι.injective).mpr nb⟩
  refine ⟨g,?_⟩
  refine ⟨?_,?_,?_,⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
  · exact (map_mul ι a a).symm.trans (congrArg ι x)
  · exact (map_mul ι a c).symm.trans ((congrArg ι y).trans (map_neg ι _))
  · simpa only [g,map_add,map_mul] using congrArg ι z

def dir (i : Fin 3) := ![g.a,g.c,g.a+g.c] i
def alt (i : Fin 3) := ![0,g.b,g.b] i
def edge (i : Fin 3) := ![Edge.x,Edge.y,Edge.z] i

lemma det (i j) (d : i≠j) : g.dir i*g.alt j-g.alt i*g.dir j≠0 := by
  have n := mul_ne_zero g.na g.nb
  fin_cases i <;> fin_cases j <;> try exact (d rfl).elim
  · change g.a*g.b-0*g.c≠0
    rwa [zero_mul,sub_zero]
  · change g.a*g.b-0*(g.a+g.c)≠0
    rwa [zero_mul,sub_zero]
  · change g.c*0-g.b*g.a≠0
    rw [mul_zero,zero_sub,neg_ne_zero,mul_comm];exact n
  · change g.c*g.b-g.b*(g.a+g.c)≠0
    convert neg_ne_zero.mpr n using 1
    ring
  · change (g.a+g.c)*0-g.b*g.a≠0
    rw [mul_zero,zero_sub,neg_ne_zero,mul_comm];exact n
  · change (g.a+g.c)*g.b-g.b*g.c≠0
    convert n using 1
    ring

end Mix
end
end Three.RealPhase.Fibre
