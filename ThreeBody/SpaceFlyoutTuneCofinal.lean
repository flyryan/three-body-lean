module

public import ThreeBody.SpaceFlyoutTuneTranslate

/-! # Arbitrarily accurate observations without ever inverting a singular timestamp -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Arithmetic Burrau
open Tidal.Shooting
open Tidal.Shooting.Tilt (mass initial base normal)
namespace Enclosures
namespace Tune
open Detect (cut cut_in)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {z : ℝ → Phase}
  {p k l e t s r : ℝ} {a : Number} {i j m n b : ℕ} {u : ℚ}
noncomputable def cost (p k : ℝ) := mass.energyOf initial (Tilt.velocity p k)
noncomputable def sample (p k : ℝ) (z : ℝ → Phase) (m : ℕ) :=
  diskPath mass (cost p k) z (cut m)

variable (H : Start mass initial (Tilt.velocity p k) z) (hp : 1 ≤ p) (hk : |k| ≤ 1/100)

include H hp hk
theorem realized :
    Tendsto (fun m => stamp (sample p k z m)) atTop atTop := by
  have hr : Run mass (cost p k) z := H.motion
  have ht : ∀ t : ℝ, t ∈ lifetime mass (cost p k) z → ∃ s, stamp (globe mass (cost p k) z s) = t :=
    fun t hh => by rw [← hr.globe_range] at hh;exact hh
  suffices Tendsto (fun s => stamp (globe mass (cost p k) z s)) atTop atTop from
    this.comp (Detect.reaches (width_pos _ _))
  apply tendsto_atTop.mpr
  intro t
  have g : Slow.Trial p k _ _ := ⟨H.maximal Tilt.ordinary,hp,hk⟩
  obtain ⟨s,hs⟩ := ht (max t 0) (g.tail.future (le_max_right _ _))
  filter_upwards [eventually_ge_atTop s] with u hu
  exact (le_max_left _ _).trans (hs ▸ hr.globe_strict.monotone hu)

theorem eventually_ready (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, Ready b (unpack (sample p k z m)) := by
  have g : Slow.Trial p k _ _ := ⟨H.maximal Tilt.ordinary,hp,hk⟩
  filter_upwards [(realized H hp hk).eventually
    (g.ordinary_late.and (g.large_late (Search.noise_pos b)))] with m hm
  exact (unpacked (b:=b) (u:=0) H.motion (mass.center initial)
    (mass.center (Tilt.velocity p k)) (expanded (width mass (cost p k)) (cut m))).1.mpr hm

theorem localized (h : Located (b+1) (unpack (sample p k z m)) u) :
    |Slow.target p k - (u:ℝ)| ≤ (Search.noise b:ℝ) := by
  have g : Slow.Trial p k _ _ := ⟨H.maximal Tilt.ordinary,hp,hk⟩
  have hr := (unpacked (b:=b+1) (u:=u) H.motion (mass.center initial)
    (mass.center (Tilt.velocity p k)) (expanded (width mass (cost p k)) (cut m))).2 h
  exact Ticket.correct g (nonnegative H.motion m) hr

end Tune
end Enclosures

end ThreeBody.Space
