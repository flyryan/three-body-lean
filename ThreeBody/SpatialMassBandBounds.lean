module

public import ThreeBody.SpatialMassBandMotion

/-! # How quickly the interval can open when the heavy ratio increases -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassBand
open Rarity.Arc Rarity.Opt
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}

lemma ratio_control (hx : 11<x) (h : x≤y) : 11*(11/x-11/y)≤y-x := by
  have h₁ : 0<x := lt_trans (by norm_num) hx
  have h₂ := h₁.trans_le h
  have hh := mul_le_mul hx.le (hx.le.trans h) (by norm_num) h₁.le
  have hl := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h)
  field_simp
  linarith only [hl]

lemma Window.above (g : Window q s t) (h : Best k) : onset k<q := by
  obtain ⟨x,y,j,_⟩ := g.reaches
  obtain ⟨a,ha,hb⟩ := exists_between j.gap
  have hf := (j.strict (lower g.pos g.bound) (j.low.trans ha)).mpr ⟨ha,hb⟩
  exact (strict h.curve g.pos).mpr (hf.trans_le (h.maximal _ (j.low.trans ha)))

lemma Window.center (g : Window q s t) (h : Best k) : s<toShare k ∧ toShare k<t := by
  obtain ⟨a,b,j,ha,hb⟩ := window h (g.above h) g.bound
  obtain ⟨rfl,rfl⟩ := g.unique j
  exact ⟨ha,hb⟩

theorem Window.width (g : Window q s t) (h : Best k) :
    11*(t-s)^2≤2*(q-onset k) := by
  have hi := ratio_control h.bounds.1 (g.above h).le
  rw [show 11/onset k=summit k by rw [onset];field_simp] at hi
  obtain ⟨x,y,j,rfl,rfl⟩ := g.reaches
  linarith only [j.width (lower g.pos g.bound) h,hi]

theorem Window.motion (g : Window q s t) (j : Window r u v) (h : q<r) :
    11*(s-u)^2≤2*(r-q) ∧ 11*(v-t)^2≤2*(r-q) := by
  obtain ⟨k,hk⟩ := best
  have hi := ratio_control (hk.bounds.1.trans (g.above hk)) h.le
  obtain ⟨x,y,g',rfl,rfl⟩ := g.reaches
  obtain ⟨a,b,j',rfl,rfl⟩ := j.reaches
  have hz := div_lt_div_of_pos_left (show (0:ℝ)<11 by norm_num) g.pos h
  obtain ⟨ha,hb⟩ := j'.motion g' (lower j.pos j.bound) hz
  constructor <;> linarith only [hi,ha,hb]

end MassBand
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
