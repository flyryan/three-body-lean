module

public import ThreeBody.SpaceNewtonEventBracket

/-! # Variable-precision certificates for a labelled minimum in physical time. -/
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

/-- Strict bounds on time and separation, in the original physical units. -/
structure Report where
  label : Pair
  left : ℚ
  right : ℚ
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr, Inhabited

def Report.Contains (m : Report) (F : ℝ → Triple3) (t : ℝ) :=
  t ∈ Ioo (m.left:ℝ) (m.right:ℝ) ∧
  distance F m.label t ∈ Ioo (m.lower:ℝ) (m.upper:ℝ)

def Report.Accurate (m : Report) (F : ℝ → Triple3) :=
  ∃ t, Visit F m.label t ∧ m.Contains F t ∧
    ∀ z ∈ Ioo (m.left:ℝ) (m.right:ℝ), Visit F m.label z → z = t

def unitTime (B : Box) (g : Panel) (w : ℚ) := (w - B.time) / g.span

def Report.fit (m : Report) (B : Box) (g : Panel) : Bool :=
  let l := unitTime B g m.left
  let r := unitTime B g m.right
  let q := track g m.label
  decide (0 < l ∧ l < r ∧ r < 1) && rising q && negTest q l && posTest q r &&
    insideDistance q l r m.lower m.upper

lemma panel_lt (B : Box) (hh : 0 < g.span) :
    (B.time:ℝ) < ((g.after B).time:ℝ) := by
  change (B.time:ℝ) < ((B.time + g.span:ℚ):ℝ)
  exact_mod_cast lt_add_of_pos_right B.time hh

lemma unitTime_eq (B : Box) (r : ℚ) (hh : 0 < g.span) :
    (B.time:ℝ) + g.span*(unitTime B g r:ℝ) = r := by
  have hp : (g.span:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  unfold unitTime
  push_cast
  rw [mul_div_cancel₀ _ hp, add_sub_cancel]

variable {m : Report}

/-- The entire time bracket is inside its panel. Every local minimum
of the reported pair on that panel is the unique one in this bracket. -/
structure Isolated (F : ℝ → Triple3) (m : Report) (s e : ℝ) : Prop where
  left : s < m.left
  right : (m.right:ℝ) < e
  accurate : m.Accurate F
  unique : ∀ t ∈ Icc s e, Visit F m.label t → m.Contains F t

theorem isolate (hh : 0 < g.span)
    (hC : Tracking (track g m.label) (approach F m.label B₀.time g.span) V₀ A₀)
    (he : m.fit B₀ g = true) : Isolated F m B₀.time (g.after B₀).time := by
  simp only [Report.fit,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨hl,ho,hu⟩,hr⟩,hn⟩,hp⟩,hd⟩ := he
  have hL : 0 < (unitTime B₀ g m.left:ℝ) := by exact_mod_cast hl
  have hO := (Rat.cast_lt (K := ℝ)).mpr ho
  have hU : (unitTime B₀ g m.right:ℝ) < 1 := by exact_mod_cast hu
  obtain ⟨c,hc,hm,honly⟩ := hC.uniqueness hr hL hO hU hn hp
  obtain ⟨hgr,hth⟩ := hC.range hL hU hc hd
  have hpos : 0 < (g.span:ℝ) := by exact_mod_cast hh
  have hl₀ := unitTime_eq B₀ m.left hh
  have hr₀ := unitTime_eq B₀ m.right hh
  have hf : ((g.after B₀).time:ℝ) = (B₀.time:ℝ) + (g.span:ℝ) := Rat.cast_add _ _
  have hleft : (B₀.time:ℝ) < m.left := (lt_add_of_pos_right _ (mul_pos hpos hL)).trans_eq hl₀
  have hright : (m.right:ℝ) < (g.after B₀).time :=
    hr₀.symm.trans_lt ((add_lt_add_right (mul_lt_of_lt_one_right hpos hU) _).trans_eq hf.symm)
  let t : ℝ := B₀.time + g.span*c
  have hv : Visit F m.label t :=
    (visit_iff _ _ _ _ hpos.ne').mp ⟨hth,hm⟩
  have hb : m.Contains F t :=
    ⟨⟨hl₀.symm.trans_lt (add_lt_add_right (mul_lt_mul_of_pos_left hc.1 hpos) _),
      (add_lt_add_right (mul_lt_mul_of_pos_left hc.2 hpos) _).trans_eq hr₀⟩,hgr⟩
  have huniq : ∀ z ∈ Icc (B₀.time:ℝ) ((g.after B₀).time:ℝ), Visit F m.label z → z = t := by
    intro z hz hvz
    obtain ⟨x,hx,rfl⟩ := on_span (g := g) (B₀ := B₀)
      (by rwa [uIcc_of_le (panel_lt _ hh).le])
    rw [honly _ hx ((visit_iff _ _ _ _ hpos.ne').mpr hvz).2]
  exact ⟨hleft,hright,⟨t,hv,hb,fun z hz => huniq z
    ⟨hleft.le.trans hz.1.le,hz.2.le.trans hright.le⟩⟩,
    fun z hz hw => (huniq z hz hw).symm ▸ hb⟩

end Newton

end ThreeBody.Space
