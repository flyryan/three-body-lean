module

public import ThreeBody.SpatialDirectional

/-! # One plan for every request between now and a signed deadline -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

namespace Shared

variable {j' n : ℕ} {C : Cache Sphere} {back₀ : Bool} {R₀ : ℝ}

lemma nearer (ht : t ∈ Icc (min 0 T) (max 0 T)) : |t| ≤ |T| :=
  abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans ht.1,
    ht.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩

lemma inner_interval (ht : t ∈ Icc (min 0 T) (max 0 T)) :
    Icc (min 0 t) (max 0 t) ⊆ Icc (min 0 T) (max 0 T) :=
  Icc_subset_Icc (le_min (min_le_left _ _) ht.1) (max_le (le_max_left _ _) ht.2)

lemma reach_le (M : Masses) (e : ℝ) (hb : 0 < b) (ht : |t| ≤ |T|) :
    reach M e |t| b ≤ reach M e |T| b := by
  have := Meter.gain_pos M hb
  unfold reach
  exact max_le_max le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht two_pos.le) (by positivity))

/-- A common plan only needs a bound on the half of the time axis being queried. -/
theorem corridor_query (H : Run M e z)
    (hp : Fits P M e T ε b (reach M e |T| b)) (hw : Corridor M e z T b)
    (hC : Accurate P M e (pack (z 0) 0) C) (ht : t ∈ Icc (min 0 T) (max 0 T)) :
    ∃ w ∈ (query P C t).1, ValidTicket t ε w := by
  have hw' : Corridor M e z t b := fun u hu => hw u (inner_interval ht hu)
  obtain ⟨s,hs,hl,_⟩ := (corridor_reaches H hp.fine.pos hw').target
  exact directional_cover H (window_fits hp (nearer ht)) hC hw' hs
    (hl.trans (reach_le _ _ hp.fine.pos (nearer ht)))

/-- The radius at a two-body collision is a radius of the system as a
whole, so no lower bound on individual pair distances is needed. -/
theorem size_query (hs : Safe M X V T a) (hi : Covers i X) (hε : 0 < ε)
    (hC : Accurate (ofFloor M X V i T ε a) M (M.energyOf X V) (starting M X V i) C)
    (ht : t ∈ Icc (min 0 T) (max 0 T)) :
    ∃ w ∈ (query (ofFloor M X V i T ε a) C t).1, ValidTicket t ε w := by
  obtain ⟨z,H,h₀⟩ := (hi.ready M V).run
  have hw := floor_corridor H.motion hs.1 (hs.2 _ H)
  rw [h₀] at hw
  rw [starting,←h₀] at hC
  exact corridor_query H.motion (budget_fits _ _ _ _ (guardAt_pos _ _ _ hs.1 _) hε)
    hw hC ht

theorem size_lookup {target tol : ℚ} {C₀ : Cache Point}
    (hs : Safe M X V T a) (hi : Covers i X) (hε : 0 < tol)
    (hP : P = ofFloor M X V i T tol a)
    (hC : Accurate P M (M.energyOf X V) (starting M X V i) C₀.real)
    (ht : (target:ℝ) ∈ Icc (min 0 T) (max 0 T)) :
    (lookup P C₀ target tol).isSome = true := by
  subst P
  obtain ⟨w,hw,hv⟩ := size_query hs hi (show 0 < (tol:ℝ) by exact_mod_cast hε) hC ht
  rw [← queryRat_eq] at hw
  obtain ⟨w',hw',rfl⟩ := List.mem_map.mp hw
  exact List.find?_isSome.mpr ⟨w',hw',(ticket_iff _ _ _).mpr hv⟩

end Shared

end Horizon

end ThreeBody.Space
