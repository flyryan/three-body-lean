module

public import ThreeBody.SpaceNewtonSurfaceStep

/-! # Transport threshold regularity back to physical time. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

variable {m : Report} {ms : List Report} {gs : List Panel}

open Enclosures (Problem)
variable {P₀ : Problem} {h₀ : P₀.Valid} {T γ eQ eV : ℚ}

variable {a : Fin (ms.length+1) → ℝ} {τ : Fin ms.length → ℝ}

namespace Surface

variable {q : Pair} {e y₀ y₁ y₂ y₃ u₁ u₂ : ℝ}

lemma normal (hc : Tracking b U V₀ A₀) (hx : x ∈ Icc (0:ℝ) 1)
    (he : transverse b = true) : Regular (fun x => ‖U x‖) x := by
  intro hd
  change ‖U x‖ = 3/5 at hd
  have hn : ⟪U x,V₀ x⟫ ≠ 0 := nonzero hc hx he hd
  have hl := (hc.vel x hx).norm_sq.sqrt (by rw [hd]; norm_num)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hl
  refine ⟨_,hl,div_ne_zero (mul_ne_zero (by norm_num) hn) ?_⟩
  rw [hd]
  norm_num

lemma external_time (hh : h ≠ 0)
    (hc : Tracking b (approach F p t h) V₀ A₀) (hx : x ∈ Icc (0:ℝ) 1)
    (he : transverse b = true) : Regular (distance F p) (t+h*x) := by
  intro hd
  obtain ⟨m,hm,hm'⟩ := normal hc hx he hd
  have ho : (t+h*x-t)/h = x := by field_simp; ring
  have ha : HasDerivAt (fun z => ‖approach F p t h z‖) m ((t+h*x-t)/h) := ho.symm ▸ hm
  have hw := ha.comp (h := fun z => (z-t)/h) (t+h*x)
    (((hasDerivAt_id' _).sub_const t).div_const h)
  have hq : (fun z => ‖approach F p t h z‖) ∘ (fun z => (z-t)/h) = distance F p := by
    funext v
    simp only [Function.comp_apply,approach,mul_div_cancel₀ _ hh,add_sub_cancel,distance]
  rw [hq] at hw
  exact ⟨_, hw, mul_ne_zero hm' (div_ne_zero one_ne_zero hh)⟩

structure Slice (F : ℝ → Triple3) (B₀ : Box) (g : Panel) : Prop where
  gaps : ∀ x ∈ Icc (0:ℝ) 1, Apart (F (B₀.time+g.span*x)) g.gap
  curves : ∀ p, ∃ V₀ A₀, Tracking (track g p) (approach F p B₀.time g.span) V₀ A₀

lemma slice_of_check (hg : check L B₀ g = true) (hl : L.Matches M)
    (H : MaximalFlight M Q V D F) (hb : At B₀ D F) : Slice F B₀ g :=
  ⟨fun _ hx => (covers_flight hg hl H (hb.auxiliary H) hx).2.1,
    fun p => ⟨_,_,tracking hg hl H hb p⟩⟩

lemma clear_gap (ha : Apart (F x) d) (hd : 3/5 < d) : Clear F x := by
  intro i
  apply lt_of_lt_of_le hd
  cases i
  · exact ha.1
  · exact ha.2.1
  · exact ha.2.2

lemma Clear.regular (hc : Clear F t) (p : Pair) : Regular (distance F p) t :=
  fun he => ((hc p).ne' he).elim

lemma Slice.regular (hc : Slice F B₀ g) (hh : 0 < g.span)
    (he : robust g = true) (ht : t ∈ Icc (B₀.time:ℝ) ((g.after B₀).time:ℝ))
    (p : Pair) : Regular (distance F p) t := by
  obtain ⟨x,hx,rfl⟩ := on_span (g := g) (B₀ := B₀)
    (by rwa [uIcc_of_le (panel_lt _ hh).le])
  simp only [robust,Bool.or_eq_true,decide_eq_true_eq] at he
  rcases he with hr | hr
  · have hu := (Rat.cast_lt (K := ℝ)).mpr hr
    push_cast at hu
    exact (clear_gap (hc.gaps x hx) hu).regular p
  obtain ⟨_,_,ht⟩ := hc.curves p
  exact external_time (by exact_mod_cast hh.ne') ht hx (allPairs_ok hr p)

end Surface

end Newton

end ThreeBody.Space
