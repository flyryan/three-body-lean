module

public import Horizon.Place

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

variable {S : Finset Profile} {k : ℕ} {f : Profile → ℝ[X]}

open scoped Classical

lemma clear_poles (a : ∀ g∈S, Branch g (denom g) (invr g))
    (h : ∑ g∈S, (f g : ps)*invr g^k=0) :
    ∑ g∈S, embed (f g)*(∏ j∈S.erase g, lifted j^k)=0 := by
  let U := (integralClosure ℝ[X] ps).val
  have hU : Function.Injective U := by intro x y e;exact Subtype.ext e
  apply hU
  rw [map_sum,map_zero,←mul_zero (∏ j∈S, denom j^k),←h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g b
  have c := (a g b).inverse
  have e := congrArg (fun z => z^k) c
  simp only [mul_pow,one_pow] at e
  rw [map_mul,map_prod,←Finset.mul_prod_erase _ (fun j => denom j^k) b]
  have t : U (embed (f g)) = (f g : ps) := to_poly _
  rw [t]
  simp only [map_pow,show ∀ j,U (lifted j)=denom j from fun _ => rfl]
  linear_combination -(f g : ps)*(∏ j∈S.erase g, denom j^k)*e

/-- Separating a shared quadratic factor without evaluating any infinite
series at a nonreal argument. -/
theorem isolate (a : ∀ g∈S, Branch g (denom g) (invr g)) (hk : 0<k)
    (h : ∑ g∈S, (f g : ps)*invr g^k=0)
    {g : Profile} (hg : g∈S) {z : ℂ} (hz : z.im≠0)
    (eq : aeval z (curve g)=0) : aeval z (f g)=0 := by
  obtain ⟨P,p,r⟩ := place z
  have d : lifted g ∈ P := p.mem_of_pow_mem 2 (by
    rw [lifted_sq (a g hg)]
    exact (r _).mpr eq)
  let T (u : Profile) := embed (f u)*(∏ j∈S.erase u, lifted j^k)
  have u : ∑ t∈S.erase g,T t∈P := by
    refine P.sum_mem ?_
    intro t l
    apply P.mul_mem_left
    exact P.prod_mem (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp l).1.symm,hg⟩)
      (P.pow_mem_of_mem d k hk)
  have e : T g ∈ P := by
    have v : T g + ∑ t∈S.erase g,T t=0 :=
      (Finset.add_sum_erase _ T hg).trans (clear_poles a h)
    exact (P.add_mem_iff_left u).mp (by rw [v];exact P.zero_mem)
  apply (r _).mp
  refine (p.mem_or_mem e).resolve_right ?_
  intro t
  obtain ⟨i,ig,ip⟩ := Ideal.IsPrime.prod_mem_iff.mp t
  obtain ⟨w,l⟩ := Finset.mem_erase.mp ig
  have v := P.pow_mem_of_mem (p.mem_of_pow_mem k ip) 2 (by decide)
  rw [lifted_sq (a i l)] at v
  exact w (curve_unique hz ((r _).mp v) eq)

end Horizon
