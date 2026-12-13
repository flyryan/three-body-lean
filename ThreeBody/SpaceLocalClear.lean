module

public import ThreeBody.SpaceLocalCartesian

/-! # Certifying that a physical output is an ordinary triangle -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

open ThreeBody.Release
open Enclosures hiding Point
variable {d : Input} {p : Params Cell} {i : Row Cell} {f : ℝ → Phase}
  {c : Circuit.Plan} {vs : List Choice} {ys : Path} {v : Answer}
  {X : Sphere} {T : ℝ} {ε y₂ y₃ : ℚ} {u : Target}

open Horizon.Shared (compact outputBits compact_error)
variable {sys : Enclosures.System} {X₀ V₀ : Trio} {h₀ : Ordinary X₀} {t₀ : Number}
  {D : Set ℝ} {F : ℝ → Triple3} {res : Search.Positions}

def differs (ε : ℚ) (x y : Search.Point) : Bool :=
  decide ((2*ε)^2 < (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2)

def separated (ε : ℚ) (p : Search.Positions) : Bool :=
  differs ε p.2.1 p.1 && differs ε p.2.2 p.2.1 && differs ε p.1 p.2.2

lemma different {a b : Search.Point} {U V : E} (h : differs ε a b = true)
    (hu : ‖U - Search.point a‖ < (ε:ℝ)) (hv : ‖V - Search.point b‖ < (ε:ℝ)) :
    U - V ≠ 0 := by
  intro h₀
  have he := sub_eq_zero.mp h₀
  rw [he,norm_sub_rev] at hu
  have hd := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add hu hv)
  have hs : ‖Search.point a - Search.point b‖^2 < (2*(ε:ℝ))^2 := by
    exact pow_lt_pow_left₀ (by linarith) (norm_nonneg _) (by decide)
  rw [norm3] at hs
  have hl : (2*(ε:ℝ))^2 < ((a 0:ℝ)-b 0)^2 + ((a 1:ℝ)-b 1)^2 + ((a 2:ℝ)-b 2)^2 := by
    unfold differs at h
    exact_mod_cast of_decide_eq_true h
  exact (not_lt.mpr hs.le) hl

lemma separated_ok {q : Triple3} (h : separated ε res = true)
    (hq : ‖q - Search.realize res‖ < (ε:ℝ)) : Sundman.ordinary q := by
  simp only [separated,Bool.and_eq_true] at h
  rw [Prod.norm_def,Prod.norm_def,max_lt_iff,max_lt_iff] at hq
  exact (ordinary_edges q).mpr
    ⟨different h.1.1 hq.2.1 hq.1,different h.1.2 hq.2.2 hq.2.1,different h.2 hq.1 hq.2.2⟩

theorem ordinary_at (H : MaximalFlight sys.physical (points X₀) (points V₀) D F)
    (hb : evolve c k sys X₀ V₀ h₀ vs = some ys) (he : 0 < ε)
    (hy : physical k sys X₀ V₀ h₀ ys t₀ ε n = some res) (h : separated ε res = true) :
    t₀.val ∈ D ∧ Sundman.ordinary (F t₀.val) := by
  obtain ⟨ht,ho⟩ := physical_ok H hb he hy
  exact ⟨ht,separated_ok h ho⟩

end Local

end ThreeBody.Space
