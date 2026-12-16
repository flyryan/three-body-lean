module

public import ThreeBody.SpatialMassBandScale

/-! # A square root bound for the motion of either transition -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassBand
open Rarity.Arc Rarity.Opt
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}

lemma middle (ht : 0<t) (hu : 0<u) (h : a<b) :
    ∃ k, a<k ∧ k<b ∧ (a*t+b*u)/2=k*((t+u)/2) := by
  have hp := add_pos ht hu
  exact ⟨(a*t+b*u)/(t+u),(lt_div_iff₀ hp).mpr
    (by linarith only [mul_lt_mul_of_pos_right h hu]),(div_lt_iff₀ hp).mpr
    (by linarith only [mul_lt_mul_of_pos_right h ht]),by field_simp⟩

lemma narrow (hr : floorLevel≤r) (ha : active r a) (hb : active r b)
    (h : a<b) (limit : ∀ k, a<k → k<b → summit k≤s) :
    (toShare a-toShare b)^2≤2*(s-r) := by
  obtain ⟨t,g⟩ := place hr ha
  obtain ⟨u,j⟩ := place hr hb
  have hn : ¬(t=u ∧ a*t=b*u) := by
    rintro ⟨rfl,he⟩
    exact h.ne (mul_right_cancel₀ g.region.pos.ne' he)
  obtain ⟨y,hy,hj,hg⟩ := midway g j hn
  obtain ⟨k,hk,hk',he⟩ := middle g.region.pos j.region.pos h
  rw [he] at hj
  have hx := (inside_site hj).2.trans (limit k hk hk')
  have hd := share_dist (located hr ha).1 (located hr hb).1
  have ht := shape_dist g.region j.region
  linarith only [hd,ht,hy,hg,hx]

lemma Roots.width (g : Roots r x y) (hr : floorLevel≤r) (h : Best k) :
    (toShare y-toShare x)^2≤2*(summit k-r) := by
  rw [sub_sq_comm]
  exact narrow hr g.left_ok g.right_ok g.gap
    (fun _ h₀ _ => h.maximal _ (g.low.trans h₀))

lemma Roots.motion (g : Roots r x y) (j : Roots s u v) (hr : floorLevel≤r)
    (hh : r<s) :
    (toShare u-toShare x)^2≤2*(s-r) ∧ (toShare y-toShare v)^2≤2*(s-r) := by
  obtain ⟨hx,hy⟩ := g.nested j hr hh
  have hs := hr.trans hh.le
  constructor
  · rw [sub_sq_comm]
    apply narrow hr g.left_ok ⟨j.low,hh.le.trans j.first.ge⟩ hx
    intro k hk he
    exact le_of_not_gt (fun hw =>
      he.not_ge (((j.strict hs (g.low.trans hk)).mp hw).1.le))
  rw [sub_sq_comm]
  apply narrow hr ⟨j.high,hh.le.trans j.second.ge⟩ g.right_ok hy
  intro k hk _
  exact le_of_not_gt (fun hw =>
    hk.not_ge (((j.strict hs (j.high.trans hk)).mp hw).2.le))

end MassBand
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
