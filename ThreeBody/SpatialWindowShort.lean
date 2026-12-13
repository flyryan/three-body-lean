module

public import ThreeBody.SpatialWindowOutput

/-! # Certified compact position reports with one shared table -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Horizon.Shared
open Enclosures Arithmetic
variable {P : Plan} {c : Circuit.Plan} {S : Store} {d : Problem}
  {t ε : ℚ} {q : Search.Positions} {v : Trial P}

/-- Keep the selected indices and return dyadic coordinates. The test
spends half the requested tolerance on the trajectory itself. -/
def readShort (P : Plan) (S : Store) (d : Problem) (t ε : ℚ) :
    Option (Trial P × Search.Positions) :=
  if 0 < ε then
    ((fastQuery P S.cache t).1.find? (tryTicket t (ε/2))).map
      fun w => (w.1,compact (outputBits ε) (absolute d t w.2.1))
  else none

theorem short_eq (P : Plan) (S : Store) (d : Problem) (t : ℚ) (he : 0 < ε) :
    (readShort P S d t ε).map Prod.snd =
      (readStore P S d t (ε/2)).map (compact (outputBits ε)) := by
  rw [readShort,ite_eq_left he,readStore,Option.map_map,Option.map_map]
  rfl

theorem short_ok (hc : buildStore P c d = some S) (ho : readShort P S d t ε = some (v,q)) :
    ∃ h : d.Valid, ∀ D f, d.Flight h D f →
      (t:ℝ) ∈ D ∧ ‖f t - Search.realize q‖ < (ε:ℝ) := by
  have he : 0 < ε := by
    by_contra hn
    rw [readShort,ite_eq_right hn] at ho
    contradiction
  have hh := short_eq P S d t he
  rw [ho,Option.map_some] at hh
  obtain ⟨y,hy,hq⟩ := Option.map_eq_some_iff.mp hh.symm
  change compact (outputBits ε) y = q at hq
  subst q
  obtain ⟨h,hr⟩ := readStore_ok hc hy
  refine ⟨h,fun D f H => ?_⟩
  obtain ⟨ht,hw⟩ := hr D f H
  rw [Rat.cast_div,Rat.cast_ofNat] at hw
  have hf := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    (add_lt_add hw (compact_error he y))
  rw [add_halves] at hf
  exact ⟨ht,hf⟩

/-- A single store, any number of rational times in the requested interval. -/
theorem short_window (h : d.Valid) (hs : d.spin h = true) (R : ℝ) (he : 0 < ε) :
    ∃ x y : E,
      let M := (d.system h).physical
      let X := Search.realize d.X
      let V := Search.realize d.V
      let P := flightBudget M X V x y (chart d h) R ((ε/2:ℚ):ℝ)
      M.angular X V x y ≠ 0 ∧ ∀ c : Circuit.Plan,
        ∃ S, buildStore P c d = some S ∧ S.vectors = uniqueCost P ∧
          ∀ t : ℚ, |(t:ℝ)| ≤ |R| →
            ∃ v q, readShort P S d t ε = some (v,q) ∧
              ∀ D f, d.Flight h D f →
                (t:ℝ) ∈ D ∧ ‖f t - Search.realize q‖ < (ε:ℝ) := by
  obtain ⟨x,y,hxy,hall⟩ := store_window h hs R (show 0 < ε/2 by positivity)
  refine ⟨x,y,hxy,fun c => ?_⟩
  obtain ⟨S,hc,hv,_,hread⟩ := hall c
  refine ⟨S,hc,hv,fun t ht => ?_⟩
  obtain ⟨q,hq,_⟩ := hread t ht
  have eq := short_eq (flightBudget (d.system h).physical (Search.realize d.X)
    (Search.realize d.V) x y (chart d h) R ((ε/2:ℚ):ℝ)) S d t he
  rw [hq,Option.map_some] at eq
  obtain ⟨⟨i,w⟩,hw,_⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨_,h₁⟩ := short_ok hc hw
  exact ⟨i,w,hw,h₁⟩

end Horizon.Shared

end ThreeBody.Space
