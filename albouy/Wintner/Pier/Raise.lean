module

public import Pier.Pole

@[expose] public section
noncomputable section
namespace Pier
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon Foam
open scoped Classical
variable {g : Profile} {a k : ℝ} {F G H R B U V : ps}

variable {f u v : ℝ → ℝ} {n : ℕ}

lemma integrate (h : Head f F) (hn : 0<n)
    (d : ∀ᶠ t in atTop, HasDerivAt u (f t/t^n/t) t) (l : Tendsto u atTop (𝓝 0)) :
    ∃ G, Head (fun t => t^n * u t) G ∧ D n G = -F := by
  have t : Full (fun t => t^n * u t) := by
    intro i
    obtain ⟨p,s⟩ := h.full i
    exact ⟨_,by simpa only [sub_zero] using s.raise hn d l⟩
  obtain ⟨G,j⟩ := Head.exists_head t
  refine ⟨G,j,?_⟩
  ext i
  obtain ⟨p,hp,h₀⟩ := h i
  obtain ⟨q,hq,h₁⟩ := j i
  have hs := hp.raise hn d l
  simp only [sub_zero] at hs
  rw [D_coeff,map_neg,←h₀ i le_rfl,←h₁ i le_rfl,hq.unique hs i le_rfl,liftOp]
  have c := congrArg (fun p:ℝ[X] => p.coeff i) (primitive_eq (i+n) (by omega) (p i))
  have e := coeff_eq_zero_of_natDegree_lt
    (((primitive_degree (i+n) (p i)).trans (hp.degree i le_rfl)).trans_lt (Nat.lt_succ_self i))
  simp only [coeff_sub,coeff_derivative,e,zero_mul,coeff_C_mul,Nat.cast_add] at c
  linear_combination -c

lemma twice (h : Head f F) (hn : 0<n)
    (d : ∀ᶠ t in atTop, HasDerivAt v (f t/t^(n+1)/t) t)
    (d' : ∀ᶠ t in atTop, HasDerivAt u (v t) t)
    (l : Tendsto v atTop (𝓝 0)) (l' : Tendsto u atTop (𝓝 0)) :
    ∃ G, Head (fun t => t^n * u t) G ∧ D n (D (n+1) G) = F := by
  obtain ⟨V,w,c⟩ := integrate h (Nat.succ_pos n) d l
  obtain ⟨G,t,s⟩ := integrate w hn (u:=u) (by
    filter_upwards [d',eventually_gt_atTop (0:ℝ)] with t e p
    convert e using 1
    rw [pow_succ]
    field_simp) l'
  refine ⟨G,t,?_⟩
  rw [commute,s]
  ext i
  rw [D_coeff,map_neg,mul_neg,←D_coeff,c,map_neg,neg_neg]

end Pier
