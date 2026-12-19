module

public import Axis.Weights

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {s₀ : Finset ι} {X d w : ι → E} {P : E} {i j : ι}
open Finset
variable {f a c : ι→E} {ξ : E}


def ordered {ι : Type} (v : Valuation E Γ) (s : Finset ι) (d : ι→E) :=
  s.filter (fun i => v (d i)<1)
def outside {ι : Type} (v : Valuation E Γ) (s : Finset ι) (d : ι→E) :=
  s.filter (fun i => ¬v (d i)<1)

namespace Scene
variable (k : Scene v B s₀ X d w P ξ y f a c)
include k

theorem active (p : i∈ordered v s₀ d) : Input v B ξ y (X i) (f i) (a i) (c i) (d i) (w i) := by
  obtain ⟨a,b⟩ := mem_filter.mp p
  exact ⟨k.pole.h,k.r,k.small₂,k.small,k.hf i a,k.ha i a,k.hc i a,k.pole.weights i a,
    (k.active_iff a).mp b,k.nonzero a b,k.pole.apart i a,k.pole.nonzero i a,
    k.repr i a,k.pole.dist i a⟩

theorem regular (p : i∈outside v s₀ d) : Regular B (f i) := by
  obtain ⟨a,b⟩ := mem_filter.mp p
  exact ⟨k.hf i a,sub_ne_zero.mpr (fun q => b ((k.active_iff a).mpr q.symm))⟩

theorem p_inj : Set.InjOn (fun i => c i/a i) (ordered v s₀ d) := by
  intro i hi j hj e
  have A := k.active hi
  have C := k.active hj
  change c i/a i = c j/a j at e
  have ni := (mem_filter.mp hi).1
  have nj := (mem_filter.mp hj).1
  have eq : a i*f i=a j*f j := by
    rcases k.mode with ⟨-,r⟩|r
    · rw [r i ni,r j nj,←pow_two,←pow_two,A.fn,C.fn]
    have p : a i*f i*(c i/a i)=1 := by
      rw [r i ni]; field_simp [A.an]
      simpa only [pow_two] using A.fn
    have q : a j*f j*(c j/a j)=1 := by
      rw [r j nj]; field_simp [C.an]
      simpa only [pow_two] using C.fn
    rw [e] at p
    exact mul_right_cancel₀ (right_ne_zero_of_mul (q ▸ one_ne_zero)) (p.trans q.symm)
  apply k.pole.inj ni nj
  dsimp only
  rw [A.lengths,C.lengths,mul_pow,mul_pow,A.fn,C.fn,eq,e]

theorem reg_inj (r : ∀ i∈outside v s₀ d, a i=f i)
    (p : i∈outside v s₀ d) (q : j∈outside v s₀ d)
    (g : f i^2=f j^2) (b : f i*c j=f j*c i) (n : f i≠0) : i=j := by
  have m := (mem_filter.mp p).1
  have l := (mem_filter.mp q).1
  apply k.pole.inj m l
  dsimp only
  have eq : f i*X j=f j*X i := by
    rw [k.repr i m,k.repr j l,r i p,r j q]
    linear_combination y*ξ^2*b
  have h := congrArg (fun z => z^2) eq
  rw [mul_pow,mul_pow,←g] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 n) h.symm

end Scene
end Axis
