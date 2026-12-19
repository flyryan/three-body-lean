import UmbilicBasis
import UmbilicStill

/-! A shape variation on a constant-size slice. Its rate of change
can vanish at at most one of the three mutual distances. -/
namespace Three.Umbilic
noncomputable section

variable {E : Type} [Field E] {c : ℝ →+* E} {D Z F : E → E}
  {m : Model E} {n w a : V E} {b : E} {i j : I}

structure Slice (c : ℝ →+* E) (m : Model E) (D : E → E) (a : V E) : Prop where
  dir : Delta c D
  size : D m.ρ=0
  moves : D ∘ m.x≠0
  fixed : D ∘ a=0
  offset : D (a ⋆₃ m.x)=0
  nz : a≠0

lemma slice (g : m.Geometry c) (q : m.Motion c F)
    (s : Sheet c F Z m.x m.v w n) (p : Affine c m.x n a b) (j : F m.ρ≠0)
    [CharZero E] : ∃ D, Slice c m D a := by
  have u : a≠0 := by
    intro k
    have e := p.tangent _ q.time
    rw [p.normal,k,zero_add,mul_dot,g.radius q.time.law] at e
    have z := p.unit
    rw [p.normal,k,zero_add] at z
    have t : m.ρ≠0 := fun h => j (by rw [h,q.time.law.zero])
    have y := (mul_eq_zero.mp e).resolve_right (mul_ne_zero t j)
    rw [y,zero_smul,zero_dot] at z
    exact zero_ne_one z
  let A := bracket Z F
  let t := A m.ρ/F m.ρ
  let R := fun x => A x-t*F x
  have l : Delta c R := (s.move.br s.time).sub (q.time.scale t)
  have d : R m.ρ=0 := sub_eq_zero.mpr (div_mul_cancel₀ _ j).symm
  refine ⟨R,l,d,?_,p.vector _ l,?_,u⟩
  · intro e
    change bracket Z F ∘ m.x-t • (F ∘ m.x)=0 at e
    rw [s.side,s.speed] at e
    have y := congrArg (· ⋆₃ w) e
    rw [sub_dot,mul_dot,s.orth,mul_zero,sub_zero,zero_dot] at y
    exact s.nw y
  rw [p.slope l,g.radius l.law,d,mul_zero,mul_zero,neg_zero]

namespace Slice
variable [LinearOrder E] [IsStrictOrderedRing E]
  (v : Slice c m D a) (g : m.Geometry c) (p : m.Positive)
include v g p

lemma moves_one (k : i≠j) : D (m.r i)≠0 ∨ D (m.r j)≠0 := by
  by_contra! h
  have z (l) (y : D (m.r l)=0) : m.p l ⋆₃ (D ∘ m.x)=0 := by
    have b := g.rate v.dir l
    rw [y,mul_zero,v.size,zero_sub,mul_neg,eq_comm,neg_eq_zero] at b
    exact (mul_eq_zero.mp b).resolve_left (p.coeff l).ne'
  exact v.moves (separated g.tri (g.flat _) (g.flat _) (g.split _ _ k)
    (z _ h.1) (z _ h.2) (by rw [g.radius v.dir.law,v.size,mul_zero]))

lemma transverse (h : D (m.r i)≠0) : a ×₃ m.p i≠0 := by
  intro e
  have k := double_cross a a (m.p i)
  rw [e,cross_zero] at k
  have b := congrArg (· ⋆₃ (D ∘ m.x)) k
  have z := v.offset
  rw [dif_dot v.dir.law,v.fixed,zero_dot,zero_add] at z
  rw [zero_dot,sub_dot,mul_dot,mul_dot,z,mul_zero,zero_sub,eq_comm,neg_eq_zero] at b
  have t := (mul_eq_zero.mp b).resolve_left (pos v.nz).ne'
  have j := g.rate v.dir i
  rw [v.size,t,sub_zero,mul_zero] at j
  exact mul_ne_zero (mul_ne_zero two_ne_zero (p.length _).ne') h j

end Slice
end
end Three.Umbilic
