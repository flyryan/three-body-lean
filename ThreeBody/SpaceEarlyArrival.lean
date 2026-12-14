module

public import ThreeBody.SpaceEarlyTraverse

/-! # From the early escape inequalities to the standard time 72 interface. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau
open Seven (masses initial)
namespace Early

variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k : ℝ}
/- Eight rational lower-speed estimates cover the journey. -/
set_option maxHeartbeats 800000 in
theorem Reach.far (h : Reach f T 72) (ht : T ≤ 303/5) : 32 ≤ ‖away (f 72)‖ := by
  have h0 : 9/2 ≤ ‖away (f T)‖ := by linarith only [h.initial.dist]
  have h1 : 127/16 ≤ ‖away (f (T+126/100))‖ :=
    (h.restrict (s:=T+126/100) (by constructor <;> linarith only [ht])).traverse
      (s:=T) (v:=274/100) (by constructor <;> linarith only [ht]) h0
      (by norm_num) (by linarith only [ht])
  have h2 : 182/16 ≤ ‖away (f (T+260/100))‖ :=
    (h.restrict (s:=T+260/100) (by constructor <;> linarith only [ht])).traverse
      (s:=T+126/100) (v:=257/100) (by constructor <;> linarith only [ht]) h1
      (by norm_num) (by linarith only [ht])
  have h3 : 237/16 ≤ ‖away (f (T+400/100))‖ :=
    (h.restrict (s:=T+400/100) (by constructor <;> linarith only [ht])).traverse
      (s:=T+260/100) (v:=247/100) (by constructor <;> linarith only [ht]) h2
      (by norm_num) (by linarith only [ht])
  have h4 : 292/16 ≤ ‖away (f (T+543/100))‖ :=
    (h.restrict (s:=T+543/100) (by constructor <;> linarith only [ht])).traverse
      (s:=T+400/100) (v:=241/100) (by constructor <;> linarith only [ht]) h3
      (by norm_num) (by linarith only [ht])
  have h5 : 347/16 ≤ ‖away (f (T+689/100))‖ :=
    (h.restrict (s:=T+689/100) (by constructor <;> linarith only [ht])).traverse
      (s:=T+543/100) (v:=236/100) (by constructor <;> linarith only [ht]) h4
      (by norm_num) (by linarith only [ht])
  have h6 : 402/16 ≤ ‖away (f (T+837/100))‖ :=
    (h.restrict (s:=T+837/100) (by constructor <;> linarith only [ht])).traverse
      (s:=T+689/100) (v:=233/100) (by constructor <;> linarith only [ht]) h5
      (by norm_num) (by linarith only [ht])
  have h7 : 457/16 ≤ ‖away (f (T+986/100))‖ :=
    (h.restrict (s:=T+986/100) (by constructor <;> linarith only [ht])).traverse
      (s:=T+837/100) (v:=231/100) (by constructor <;> linarith only [ht]) h6
      (by norm_num) (by linarith only [ht])
  have h8 : 32 ≤ ‖away (f 72)‖ :=
    h.traverse
      (s:=T+986/100) (v:=229/100) (by constructor <;> linarith only [ht]) h7
      (by norm_num) (by linarith only [ht])
  exact h8

theorem Reach.exit (h : Reach f T 72) (ht : T ≤ 303/5) :
    Newton.Burrau.Exit (f 72) (deriv f 72) := by
  have hr := h.far ht
  have hv : 2 ≤ radial (f 72) (deriv f 72) := by linarith only [h.speed]
  rw [radial,outward,le_div_iff₀ (by linarith only [hr])] at hv
  exact ⟨lt_trans (by norm_num : (0:ℝ)<1/288) h.inside.1,h.small.trans (by norm_num : (9:ℝ)/8<2),
    hr,hv,h.rotation⟩

/-- Nothing after the early certification time requires a numerical solution. -/
theorem Launch.finite (h : Launch f D T) (H : MaximalFlight masses Q V D f) (ht : T ≤ 303/5)
    (h₀ : ∀ s ∈ Icc (0:ℝ) T, s ∈ D ∧ Newton.Apart (f s) (1/2500)) : FiniteLeg D f := by
  have hi : T ≤ 72 := by linarith only [ht]
  have hh := h.continue (h.forever H hi) hi
  refine ⟨?_,hh.exit ht⟩
  intro s hs
  rcases le_total s T with hl | hr
  · exact h₀ s ⟨hs.1,hl⟩
  have hq := (hh.region s ⟨hr,hs.2⟩).apart
  have hn : (1:ℝ)/2500 ≤ 1/288 := by norm_num
  exact ⟨h.forever H hr,hn.trans hq.1,hn.trans hq.2.1,hn.trans hq.2.2⟩

end Early

end Burrau

end ThreeBody.Space
