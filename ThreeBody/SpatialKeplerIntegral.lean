module

public import ThreeBody.SpatialKeplerProducts

/-! # Tail estimate from the decay of a derivative -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  {F G H : ℝ → X} {A : ℝ → Y} {l m : ℝ → ℝ} {u₀ : X}

lemma inverse_deriv (hn : 0 < n) (ht : 0 < t) (c : ℝ) :
    HasDerivAt (fun s : ℝ => (c/n)/s^n) (-(c/t^(n+1))) t := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  convert ((hasDerivAt_const t (c/(n:ℝ))).div ((hasDerivAt_id' t).pow n)
    (show t^n ≠ 0 by positivity)) using 1
  simp only [Pi.pow_apply,zero_mul,zero_sub,mul_one]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one,pow_succ]
  field_simp

lemma integrate [InnerProductSpace ℝ X] [CompleteSpace X]
    (hn : 0 < n) (hf : ∀ᶠ t in atTop, HasDerivAt F (G t) t)
    (hg : Decay (n+1) G) :
    ∃ Z : X, Tendsto F atTop (𝓝 Z) ∧ Tracks n F (fun _ => Z) := by
  obtain ⟨C,hC,hg⟩ := hg
  obtain ⟨T,h⟩ := eventually_atTop.1 <| (eventually_gt_atTop 0).and (hf.and hg)
  obtain ⟨Z,he,hm⟩ := remaining (m:=F) (T:=T)
    ((tendsto_pow_atTop (α:=ℝ) hn.ne').const_div_atTop (C/n)) (by
      intro a ha
      obtain ⟨hp,hd,hh⟩ := h a ha
      refine ⟨by positivity,_,_,hd,inverse_deriv hn hp C,?_⟩
      rw [neg_neg]
      exact hh)
  refine ⟨Z,he,C/n,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  rw [norm_sub_rev]
  exact hm t ht

lemma Tracks.limit (h : Tracks n F (fun _ => u₀)) (hn : n ≠ 0) :
    Tendsto F atTop (𝓝 u₀) := by
  have ht := (Decay.limit h hn).add (tendsto_const_nhds (x:=u₀))
  simpa only [sub_add_cancel,zero_add] using ht

lemma Tracks.refl (n : ℕ) (F : ℝ → X) : Tracks n F F := by
  simpa only [Tracks,sub_self] using Decay.zero (X:=X) n

lemma Tracks.symm (h : Tracks n F G) : Tracks n G F :=
  Decay.dom h (Eventually.of_forall (fun _ => (norm_sub_rev _ _).le))

lemma Tracks.trans (h : Tracks n F G) (k : Tracks n G H) : Tracks n F H :=
  Decay.eq (Decay.add h k) (Eventually.of_forall (fun _ => sub_add_sub_cancel _ _ _))

lemma Tracks.weaken (h : Tracks n F G) (hi : i ≤ n) : Tracks i F G := Decay.weaken h hi

lemma Tracks.error (h : Tracks n F G) : Decay n (fun t => F t-G t) := h

end Tidal.Scattering

end ThreeBody.Space
