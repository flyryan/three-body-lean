module

public import ThreeBody.SpaceNewtonSecTest

/-! # A uniform secant estimate for radial velocity near a marked zero. -/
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

variable {η : ℚ}
variable (hd : x ≠ y) (hz : Zoom C m g r₁ p₀ η)
  (hsync : p₀.sync b₁ g)
  (hh : (monitor C g r₁ p₀.label).Hit p₀ (g.short C.size) (g.long C.size))


def spin (R : ℕ) (b : Anchor) (g : Sheet) (i : Pair) (x : ℝ) (F : ℝ → Triple3) :=
  ray F i (b.time R x) (timeValue R g.span x)

lemma spin_eq (R : ℕ) (b : Anchor) (g : Sheet) (i : Pair) (x : ℝ)
    (F : ℝ → Triple3) (t : ℝ) :
    spin R b g i x F t =
    atScale R (optic g i) x t * atScale R (diff (optic g i)) x t + gapRadial R g i x t +
    (⟪separation R g i x t,edge i (rate R b g x F t)⟫ +
    ⟪edge i (off R b g x F t),relspeed R g i x t + edge i (rate R b g x F t)⟫) := by
  change ⟪link R b g i x F t,flow R b g i x F t⟫ = _
  rw [link_eq,flow_eq,inner_add_left,inner_add_right,gapRadial,radialPair]
  ring

include hg hc hl hn HF HG hx hy hb hd hz in
lemma ray_change (ht : t ∈ Icc (0:ℝ) 1) (hρ : |t-1/2| ≤ width C.size g p₀) :
    |spin C.size b₁ g p₀.label x F t - spin C.size b₁ g p₀.label y G t| ≤
      (rayFee C.size m g r₁ p₀:ℝ) * |x-y| := by
  have hf := hg.fence
  have hm := hc.smooth
  let i := p₀.label
  let R := C.size
  let f := optic g i
  have ha : Bound |x-y| 16 1 (atScale R f x t) (atScale R f y t) := by
    simpa only [Nat.cast_ofNat,R,f,optic] using narrow hf.size (hm.optic i).1 hx hy (in_unit ht)
  have hd' := moving (diff f) [] hf.size hz.2.2.1 hx hy ht hρ
  simp only [timeValue,ev,zero_div,sub_zero] at hd'
  have h₁ := (ha.mul hd').add (area_rate hf hm i hx hy (in_unit ht))
  have he := roomed hg hc hl hn HF HG hx hy hb hd i ht
  have hu : Bound |x-y| 32 1 (separation R g i x t) (separation R g i y t) :=
    edges i (soft hf.size hm.atq hx hy (in_unit ht))
  have hv : Bound |x-y| 32 1 (relspeed R g i x t) (relspeed R g i y t) :=
    edges i (soft hf.size hm.atv hx hy (in_unit ht))
  have hk : (room C.size m g r₁:ℝ) ≤ 1 := by exact_mod_cast hz.1
  have hv' := (hv.add he.2).weaken (abs_nonneg _)
    (show 32+2*(room C.size m g r₁:ℝ) ≤ 34 by linarith only [hk])
    (show 1+2*(room C.size m g r₁:ℝ) ≤ 3 by linarith only [hk])
  have h₂ := (hu.innerProd he.2).add (he.1.innerProd hv')
  rw [spin_eq,spin_eq]
  refine (h₁.add h₂).rise.trans ?_
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simp only [i,f,rayFee,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  linarith only

end Ribbon.Sec

end Newton

end ThreeBody.Space
