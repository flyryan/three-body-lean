module

public import ThreeBody.SpatialMassBandStrict

/-! # Every intermediate light mass ratio admits a strict gain -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassBand
open Rarity.Arc Rarity.Opt
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}

def floorLevel : ℝ := 94006/100000

lemma floor_pos : 0<floorLevel := by norm_num [floorLevel]

def active (r k : ℝ) : Prop := 1<k ∧ r≤summit k

lemma place (hr : floorLevel≤r) (h : active r k) :
    ∃ t, Opt.Site r t (k*t) := by
  obtain ⟨t,g⟩ := (feasible_iff h.1 (floor_pos.trans_le hr)).mpr h.2
  exact ⟨t,at_room h.1 hr g⟩

lemma inside_site (g : Opt.Site r t (k*t)) : active r k := by
  have he : k*t/t=k := mul_div_cancel_right₀ k g.region.pos.ne'
  have hk := g.region.strip.curve
  have hh := g.room
  rw [he] at hk hh
  exact ⟨hk,(peak hk).bound _ ⟨t,hh⟩⟩

lemma weight (ht : 0<t) (hu : 0<u) (hx : a<k) (hy : k<b) :
    ∃ p : ℝ, 0<p ∧ p<1 ∧ k*((1-p)*t+p*u)=(1-p)*(a*t)+p*(b*u) := by
  have hr := mul_pos (sub_pos.mpr hx) ht
  have hs := mul_pos (sub_pos.mpr hy) hu
  have hh := add_pos hr hs
  refine ⟨(k-a)*t/((k-a)*t+(b-k)*u),div_pos hr hh,(div_lt_one hh).mpr ?_,?_⟩
  · linarith only [hs]
  field_simp
  ring

theorem interior (hr : floorLevel≤r) (h₁ : active r a) (h₂ : active r b)
    (hx : a<k) (hy : k<b) : r<summit k := by
  obtain ⟨t,g⟩ := place hr h₁
  obtain ⟨u,j⟩ := place hr h₂
  obtain ⟨p,hp,hu,ha⟩ := weight g.region.pos j.region.pos hx hy
  have hn : ¬(t=u ∧ a*t=b*u) := by
    rintro ⟨rfl,h⟩
    exact (hx.trans hy).ne (mul_right_cancel₀ g.region.pos.ne' h)
  obtain ⟨s,hf,hg⟩ := strictly g j hp hu rfl ha hn
  exact hf.trans_le (inside_site hg).2

end MassBand
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
