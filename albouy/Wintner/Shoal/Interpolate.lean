module

public import Shoal.Bind

@[expose] public section
noncomputable section
namespace Shoal
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding cut Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r : ℝ} {i j : ι}
open Sail
variable {g : Profile} {n : V ℝ}
open Shadow
open Tide Reef Foam

local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))
local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {c : ℝ} {R : Graph}
variable {α : ℂ} {h : Profile} {F H : bk}
variable {J : Row ι ℂ} {A B : ℂ} {N : ℕ}
variable {c₁ c₂ c₃ : ℤ}
local notation "ve" => (V bk)
local notation "vz" => (V cz)
variable {L : Grid ι} {k a : ℝ}
open Wake
open Inlet
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
/-- Interpolation on a finite set. At a chosen value of the observable,
    subtract the desired constant and divide out the corresponding factor. -/
theorem interpolate {E : Type} (P : (E → ℂ) → Prop)
    (lin : ∀ f g, P f → P g → ∀ r : ℂ, P (fun i=>f i + r*g i))
    (A : E→ℂ) (s : Finset E)
    (f : E→ℂ) (support : ∀ i, i∉s → f i=0)
    (mom : ∀ n : ℕ, P (fun i=>f i * (A i)^n))
    (φ : ℂ→ℂ) : P (fun i=>f i * φ (A i)) := by
  induction s using Finset.induction_on generalizing f φ with
  | empty =>
    have w : f=0 := funext (fun i=>support i (by simp))
    simpa only [w,Pi.zero_apply,zero_mul] using (mom 0)
  | @insert a s h ih =>
    have b : P f := by simpa using mom 0
    let F := fun i=> f i*(A i-A a)
    let ψ := fun z=> (φ z-φ (A a))/(z-A a)
    have t : ∀ i, i∉s → F i=0 := by
      intro i j
      by_cases x : i=a
      · simp [F,x]
      simp [F,support i (by simp [j,x])]
    have m (n : ℕ) : P (fun i=>F i*A i^n) := by
      convert lin _ _ (mom (n+1)) (mom n) (-A a) using 1
      funext i
      simp only [F,pow_succ]
      ring
    convert lin _ _ (ih F t m ψ) b (φ (A a)) using 1
    funext i
    by_cases w : A i=A a
    · simp [w,F,mul_comm]
    unfold F ψ
    have e := sub_ne_zero.mpr w
    field_simp
    ring

/-- One real parameter separates a finite list of affine functions,
    even when their coefficients are complex. -/
lemma distinguish {E : Type} [Fintype E] (u v : E→ℂ) :
    ∃ c : ℝ, ∀ i j, u i+c*v i=u j+c*v j → u i=u j ∧ v i=v j := by
  let exclude (p : E×E) := ((u p.2-u p.1)/(v p.1-v p.2)).re
  obtain ⟨c,n⟩ := Infinite.exists_notMem_finset (univ.image exclude)
  refine ⟨c,fun i j e=>?_⟩
  by_cases k : v i=v j
  · rw [k] at e
    exact ⟨add_right_cancel e,k⟩
  exfalso
  apply n
  apply mem_image.mpr
  refine ⟨(i,j),mem_univ _,?_⟩
  have x : (u j-u i)/(v i-v j)=c := by
    rw [div_eq_iff (sub_ne_zero.mpr k)]
    linear_combination -e
  simp [exclude,x]

theorem interpolate_pair {E : Type} [Fintype E] (P : (E → ℂ) → Prop)
    (lin : ∀ f g, P f → P g → ∀ r : ℂ, P (fun i=>f i + r*g i))
    (A B f : E→ℂ)
    (mom : ∀ (c : ℝ) (n : ℕ), P (fun i=>f i * (A i + c*B i)^n))
    (φ : ℂ→ℂ→ℂ) : P (fun i=>f i * φ (A i) (B i)) := by
  obtain ⟨c,s⟩ := distinguish A B
  let l := fun i => A i + c * B i
  let ψ := fun z=>if h : ∃ i,l i=z then φ (A h.choose) (B h.choose) else 0
  convert interpolate P lin l univ f (by simp) (mom c) ψ using 1
  funext i
  have hi : ∃ j,l j=l i := ⟨i,rfl⟩
  change f i * φ (A i) (B i) = f i * ψ (l i)
  rw [show ψ (l i)=φ (A hi.choose) (B hi.choose) from dite_eq_left hi,(s _ _ hi.choose_spec).1,
    (s _ _ hi.choose_spec).2]

end Shoal
