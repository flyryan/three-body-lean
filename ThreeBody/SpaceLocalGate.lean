module

public import ThreeBody.SpaceLocalProject

/-! # Checking absolute physical times on signed meter intervals -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

open Horizon.Shared (Point)
variable {C : Config} {a : Jet} {b : Row Jet} {p : Params Cell} {L l h q ε : ℚ}
  {f : ℝ → Phase} {A : Sphere} {T : ℝ}

variable {u : Target} {y₂ y₃ : ℚ} {w : Point} {i : Row Cell}

/-- A bracket is always rechecked. Selection of the interval, endpoints
and direction can therefore be handled by any search procedure. -/
def inspect (C : Config) (b : Row Jet) (u : Target) (ε l h : ℚ) : Option Point :=
  if 0 ≤ l ∧ l ≤ h ∧ h ≤ 1 ∧ straddles C b u l h = true ∧
      small C.bits (radius C b l h) (value C l b.2.2) ε = true then
    some (snapshot C b l)
  else none

theorem inspect_ok {v : ℝ → Sphere} (hv : Continuous v) (ha : ∀ x, ‖v x‖ ≤ 1)
    (hp : ∀ x, 0 < (v x).2.2) (hb : Family C b v) (hu : u.Covers T)
    (hw : Search.FractionsAt M C.bits y₂ y₃)
    (ht : inspect C b u ε l h = some w) :
    ∃ x ∈ Icc (l:ℝ) (h:ℝ), stamp (v x) = T ∧
      ‖projected M (v x) - Search.realize (w.positions y₂ y₃)‖ < (ε:ℝ) := by
  unfold inspect at ht
  split at ht
  next hg =>
    cases ht
    obtain ⟨hl,ho,hh,hs,hp'⟩ := hg
    obtain ⟨x,hx,he⟩ := contains hv ha hp hb hu hl hh ho hs
    have hc := hb x ⟨(Rat.cast_nonneg.mpr hl).trans hx.1,
      hx.2.trans (by exact_mod_cast hh)⟩
    exact ⟨x,hx,he,project_ok hw (ha x) (near_snapshot hc hl hh hx) hp'⟩
  contradiction

/-- A passing segment is a uniform enclosure at each normalized time. -/
def Encloses (M : Masses) (e : ℝ) (f : ℝ → Phase) (s : ℝ)
    (C : Config) (L : ℚ) (b : Row Jet) :=
  Family C b (fun x => globe M e f (s + L*x))

theorem encloses (H : Run M e f)
    (hp : Represents (Member C.bits) p M e t)
    (ha : Tracks (Member C.bits) (output i) (globe M e f s))
    (hc : check C p i L b = true) : Encloses M e f s C L b :=
  fun _ hx => valid_step H.globe_deriv hp ha hc hx

/-- No lower bound on a pair distance or on the derivative of the
physical time map is used in the acceptance proof. -/
theorem Encloses.hit (hb : Encloses M e f s C L b) (H : Run M e f) (hu : u.Covers T)
    (hw : Search.FractionsAt M C.bits y₂ y₃)
    (ht : inspect C b u ε l h = some w) :
    T ∈ lifetime M e f ∧ ‖orbit M e f T - Search.realize (w.positions y₂ y₃)‖ < (ε:ℝ) := by
  have hc : Continuous (globe M e f) :=
    continuous_iff_continuousAt.mpr fun t => (H.globe_deriv t).continuousAt
  obtain ⟨x,_,hx,he⟩ := inspect_ok
    (show Continuous (fun x : ℝ => globe M e f (s + L*x)) from
      hc.comp (continuous_const.add (continuous_const.mul continuous_id)))
    (fun _ => globe_bound _ _ _ _) (fun _ => globe_positive _ _ _ _) hb hu hw ht
  rw [←hx]
  refine ⟨H.globe_range ▸ mem_range_self _,?_⟩
  rwa [←H.globe_positions]

end Local

end ThreeBody.Space
