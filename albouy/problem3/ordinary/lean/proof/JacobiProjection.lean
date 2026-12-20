import JacobiGeometry

/-! The radial identity determines the missing acceleration component for a
nondegenerate triangle. It also checks the normalization of the force independently. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Model E} {c : ℝ →+* E} {F : E → E}

lemma project (g : m.Geometry c) (p : m.Positive) :
    m.x ⋆₃ m.force=m.ρ*m.U := by
  have t (i) : m.f i*(m.x ⋆₃ m.x-m.ρ*(m.x ⋆₃ m.p i))=m.ρ*(m.k i/m.r i) := by
    rw [g.size,Model.f,dot_comm m.x (m.p i)]
    apply mul_right_cancel₀ (pow_ne_zero 3 (p.length i).ne')
    rw [mul_right_comm,div_mul_cancel₀ _ (pow_ne_zero 3 (p.length i).ne'),
      mul_assoc m.ρ (_/_),pow_succ (m.r i) 2,←mul_assoc (_/_),mul_right_comm (_/_),
      div_mul_cancel₀ _ (p.length i).ne',g.length]
    ring
  rw [Model.normal,Model.N,Model.U,total,total,t,t,t,mul_add,mul_add]

def rhs (m : Model E) (F : E → E) :=
  (F m.ρ/m.ρ) • m.v-(2*m.K/m.ρ) • m.x-(2:E) • m.force

lemma finish (g : m.Geometry c) (p : m.Positive) (f : Delta c F)
    (v : F ∘ m.x=m.v) (b : F (F m.ρ)=2*m.K-2*m.U)
    (h : (F ∘ m.v) 0=rhs m F 0) (k : (F ∘ m.v) 1=rhs m F 1) :
    m.Motion c F := by
  refine ⟨f,v,b,?_⟩
  change F ∘ m.v=rhs m F
  have z := g.radius f.law
  rw [v] at z
  have t := congrArg F z
  rw [dif_dot f.law,v,g.kinetic,prodD f.law,b] at t
  have e : m.x ⋆₃ (F ∘ m.v-rhs m F)=0 := by
    rw [dot_sub,rhs,dot_sub,dot_sub,dot_mul,dot_mul,dot_mul,project g p,z,g.size,
      sq,←mul_assoc (_/_),←mul_assoc (_/_),div_mul_cancel₀ _ p.rho.ne',
      div_mul_cancel₀ _ p.rho.ne']
    linear_combination t
  have i : (F ∘ m.v-rhs m F) 0=0 := sub_eq_zero.mpr h
  have j : (F ∘ m.v-rhs m F) 1=0 := sub_eq_zero.mpr k
  rw [dot_comm,axis _ _ i j] at e
  exact sub_eq_zero.mp (components i j ((mul_eq_zero.mp e).resolve_right g.tri))

end
end Three.Jacobi
