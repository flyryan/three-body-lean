module

public import Oar.Frame

@[expose] public section
noncomputable section
namespace Oar
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a c : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {o : ι}


variable {S : Finset Profile} {f : Profile → ℝ[X]}

/-- A root private to one denominator detects its numerator even after
cancellation of one full quadratic factor from a pole of order seven. -/
theorem cancel_two (b : ∀ h∈S, Branch h (denom h) (invr h))
    (h : ∑ j∈S, (f j : ps)*invr j^7=0) (e : g∈S) {z : ℂ}
    (d : aeval z (Horizon.curve g)=0)
    (t : ∀ v∈S,aeval z (Horizon.curve v)=0 → v=g)
    {Q : ℝ[X]} (w : f g=Horizon.curve g*Q) : aeval z Q=0 := by
  let T (u : Profile) := embed (f u)*(∏ j∈S.erase u, lifted j^7)
  have u : lifted g^7 ∣ ∑ j∈S.erase g,T j := by
    apply Finset.dvd_sum
    intro j l
    exact dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun i=>lifted i^7) (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp l).1.symm,e⟩)) _
  have v : T g + ∑ j∈S.erase g,T j=0 :=
    (Finset.add_sum_erase _ T e).trans (clear_poles b h)
  have y : lifted g^7 ∣ T g := (eq_neg_of_add_eq_zero_left v).symm ▸ dvd_neg.mpr u
  have l : lifted g≠0 := by
    intro z
    have z' : denom g=0 := congrArg (integralClosure ℝ[X] ps).val z
    have h := (b g e).inverse
    rw [z',zero_mul] at h
    exact zero_ne_one h
  unfold T at y
  rw [w,map_mul,←lifted_sq (b g e),mul_assoc,show (7:ℕ)=2+5 by decide,pow_add] at y
  have n := (mul_dvd_mul_iff_left (pow_ne_zero 2 l)).mp y
  obtain ⟨P,p,r⟩ := place z
  have i : lifted g ∈ P := p.mem_of_pow_mem 2 (by rw [lifted_sq (b g e)];exact (r _).mpr d)
  apply (r _).mp
  refine (p.mem_or_mem (P.mem_of_dvd n (P.pow_mem_of_mem i 5 (by decide)))).resolve_right ?_
  intro x
  obtain ⟨j,hj,a⟩ := Ideal.IsPrime.prod_mem_iff.mp x
  obtain ⟨o,fj⟩ := Finset.mem_erase.mp hj
  have v := P.pow_mem_of_mem (p.mem_of_pow_mem 7 a) 2 (by decide)
  rw [lifted_sq (b j fj)] at v
  exact o (t j fj ((r _).mp v))

end Oar
