import PlaneFactor
import Mathlib.Algebra.MvPolynomial.Funext

/-! Independent coordinate derivatives certify polynomial
independence. The directions of translation range over the constant
field, which need not be algebraically closed. -/
namespace Three.ZPlane
noncomputable section
open MvPolynomial
variable {k K : Type*} [Field k] [Field K] {σ : Type*} {ι : k →+* K} {x : σ → K}

lemma translate {D : K → K} (d : Law D) (base : ∀ a, D (ι a)=0)
    {a : σ → k} (h : ∀ i, D (x i)=ι (a i)) (p : MvPolynomial σ k) :
    ∃ f∈(track d).lines, f.eval 0=eval₂Hom ι x p ∧
      f.eval 1=eval₂Hom ι (fun i => x i+ι (a i)) p := by
  let J := track d
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨_,J.c_mem (x:=ι a) (base a),by rw [Polynomial.eval_C,eval₂Hom_C],
      by rw [Polynomial.eval_C,eval₂Hom_C]⟩
  | add p q hp hq =>
    obtain ⟨f,s,z,u⟩ := hp
    obtain ⟨g,t,v,w⟩ := hq
    exact ⟨_,J.lines.add_mem s t,by rw [Polynomial.eval_add,z,v,map_add],
      by rw [Polynomial.eval_add,u,w,map_add]⟩
  | mul_X p j hp =>
    obtain ⟨f,s,z,u⟩ := hp
    have m := J.shift_mem (x:=x j) (u:=ι (a j)) (h j) (base (a j))
    refine ⟨_,J.lines.mul_mem s m,?_,?_⟩ <;>
      simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
        Polynomial.eval_C,mul_zero,mul_one,add_zero,z,u,map_mul,eval₂Hom_X']

theorem coordinate_injection [CharZero K]
    (free : ∀ a : σ → k, ∃ D, Law D ∧ (∀ b, D (ι b)=0) ∧
      ∀ i, D (x i)=ι (a i)) : Function.Injective (eval₂Hom ι x) := by
  let : CharZero k := ⟨by
    intro m n e
    have t := congrArg ι e
    rw [map_natCast,map_natCast] at t
    exact Nat.cast_injective t⟩
  let : Infinite k := Infinite.of_injective (fun n : ℕ => (n:k)) Nat.cast_injective
  let U := fun i => Set.range fun t : k => x i+ι t
  have inf (i) : (U i).Infinite :=
    Set.infinite_range_of_injective (fun _ _ e => ι.injective (add_left_cancel e))
  intro p q eq
  apply MvPolynomial.map_injective ι ι.injective
  apply MvPolynomial.funext_set U inf
  intro y hy
  have exists' (i) : ∃ b, x i+ι b=y i := hy i (Set.mem_univ _)
  choose a h using exists'
  obtain ⟨D,d,b,e⟩ := free a
  obtain ⟨f,m,z,t⟩ := translate d b e p
  obtain ⟨g,n,u,v⟩ := translate d b e q
  have fg := sub_eq_zero.mp ((track d).initial_zero ((track d).lines.sub_mem m n)
    (by rw [Polynomial.eval_sub,z,u,eq,sub_self]))
  rw [fg] at t
  rw [eval_map,eval_map,←funext h]
  exact t.symm.trans v

namespace Body
variable (P : Body K)

def cols : Fin 4 → K := ![P.x,P.r,P.y,P.d]

def table (ι : k →+* K) : MvPolynomial (Fin 4) k →+* K := eval₂Hom ι P.cols

variable {P}
theorem Model.table_injective [CharZero K] (M : P.Model ι.range) :
    Function.Injective (P.table ι) := by
  apply coordinate_injection
  intro a
  obtain ⟨D,d,r,f,g,h,k⟩ := M.free (ι (a 0)) (ι (a 1)) (ι (a 2)) (ι (a 3))
  refine ⟨D,d,fun t => r _ ⟨t,rfl⟩,?_⟩
  intro i
  fin_cases i
  · exact f
  · exact g
  · exact h
  · exact k
end Body
end
end Three.ZPlane
