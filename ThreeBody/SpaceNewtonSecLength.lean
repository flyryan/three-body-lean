module

public import ThreeBody.SpaceNewtonSecRoom

/-! # Separation of the physical pair versus the fitted scalar distance. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

variable (hg : Paid C b₁ g r₁) (hc : Checked C m b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (HF : Dynamics M F) (HG : Dynamics M G)
  (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : Together C.size m b₁ x y F G)

lemma double_inner (u v : E) :
    ⟪v,u+v+u⟫ = ‖u+v‖^2-‖u‖^2 := by
  rw [inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,norm_add_sq_real,
    real_inner_comm u v]
  ring

lemma actual_length {θ ε D₁ D₂ K : ℝ} {u' v' : E}
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hu : Bound θ 32 1 u v)
    (he : Bound θ (2*K) (2*K) u' v') (hk : K ≤ 1)
    (hf : 1/128 ≤ ‖u+u'‖) (hg : 1/128 ≤ ‖v+v'‖)
    (hd : Bound θ 16 1 D₁ D₂) (hp : 0 ≤ D₁) (hq : 0 ≤ D₂)
    (ha : Bound θ ε (256*ε) (‖u‖^2-D₁^2) (‖v‖^2-D₂^2)) :
    Bound θ (128*(ε+132*K)) (100000*(ε+132*K)) (‖u+u'‖-D₁) (‖v+v'‖-D₂) := by
  have h₁ : 0 ≤ K := by linarith only [he.pos]
  have h₂ := (hu.add he).weaken hθ (show 32 + 2*K ≤ 34 by linarith only [hk])
    (show 1 + 2*K ≤ 3 by linarith only [hk])
  have hs := ha.add (he.innerProd (h₂.add hu))
  have hc : Bound θ (ε+132*K) (256*ε+140*K)
      (‖u+u'‖^2-D₁^2) (‖v+v'‖^2-D₂^2) := by
    refine (hs.weaken hθ (by linarith only) (by linarith only)).eqs ?_ ?_ <;>
      rw [double_inner] <;> ring
  have au : 1/128 ≤ ‖u+u'‖+D₁ := le_add_of_le_of_nonneg hf hp
  have av : 1/128 ≤ ‖v+v'‖+D₂ := le_add_of_le_of_nonneg hg hq
  have H := hc.div (h₂.length.add hd) (by norm_num : (0:ℝ) < 1/128) au av
  refine (H.weaken hθ (by linarith only) (by linarith only [hε,h₁])).eqs ?_ ?_
  · rw [eq_div_iff (by linarith only [au] : ‖u+u'‖+D₁ ≠ 0)]; ring
  rw [eq_div_iff (by linarith only [av] : ‖v+v'‖+D₂ ≠ 0)]; ring

include hg hc hl hn HF HG hx hy hb in
theorem length_error (hd : x ≠ y) (i : Pair) (ht : t ∈ Icc (0:ℝ) 1)
    (hk : room C.size m g r₁ ≤ 1) :
    let R := C.size
    let L := (g.layout.error R:ℝ)+132*(room R m g r₁:ℝ)
    Bound |x-y| (128*L) (100000*L)
      (‖link R b₁ g i x F t‖-atScale R (optic g i) x t)
      (‖link R b₁ g i y G t‖-atScale R (optic g i) y t) := by
  have hf := hg.fence
  have hm := hc.smooth
  have hg' := hf.guard i
  rw [hm.away] at hg'
  have h₀ : (1:ℝ)/128 ≤ ((monitor C g r₁ i).floor:ℝ) := by
    change _ ≤ ((pick i g.optics).guard C.size:ℝ)
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hg'
  have ha : 1/128 ≤ ‖link C.size b₁ g i x F t‖ :=
    h₀.trans ((hg.resolved hl hn HF hx hb.head i).1.floor t ht)
  have hb' : 1/128 ≤ ‖link C.size b₁ g i y G t‖ :=
    h₀.trans ((hg.resolved hl hn HG hy hb.tail i).1.floor t ht)
  dsimp only
  rw [link_eq] at ha hb'
  rw [link_eq,link_eq]
  refine actual_length (abs_nonneg _) (epsilon g C.size)
    (edges i (soft hf.size hm.atq hx hy (in_unit ht)))
    (roomed hg hc hl hn HF HG hx hy hb hd i ht).1 (by exact_mod_cast hk) ha hb' ?_
    (floors hf hm i hx (in_unit ht)).2 (floors hf hm i hy (in_unit ht)).2
    (gap_sq hf hm i hx hy (in_unit ht))
  simpa only [Nat.cast_ofNat,optic] using narrow hf.size (hm.optic i).1 hx hy (in_unit ht)

end Ribbon.Sec

end Newton

end ThreeBody.Space
