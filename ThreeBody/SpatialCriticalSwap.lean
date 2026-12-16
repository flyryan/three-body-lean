module

public import ThreeBody.SpatialCriticalRest
public import ThreeBody.SpaceRarityPack71
public import Mathlib.GroupTheory.Perm.Support

/-! # A transposition on the 401 roots using arithmetic Frobenius -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

variable {K : Type} [Field K] [CharP K 71]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [CharP K 71] in
lemma quad_unique {x y z : K} (hx : x^2+37*x+9=0) (hy : y^2+37*y+9=0)
    (hz : z^2+37*z+9=0) (hu : y≠x) (hv : z≠x) : y=z := by
  have ha : (y-x)*(y+x+37)=0 := by linear_combination hy-hx
  have hb : (z-x)*(z+x+37)=0 := by linear_combination hz-hx
  have ha' := (mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr hu)
  have hb' := (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hv)
  linear_combination ha'-hb'

/-- A permutation of 401 distinct reductions that acts as the 393rd
iterate of Frobenius must be a single swap. -/
theorem transposition (a : ι → K) (hi : Function.Injective a)
    (ha : ∀ i, (form K full).eval (a i)=0) (hc : Fintype.card ι=401)
    (σ : Equiv.Perm ι) (hs : ∀ i, a (σ i)=(fun z : K => z^71)^[393] (a i)) :
    σ.IsSwap := by
  obtain ⟨i,hm⟩ := some_moved a hi ha (by omega)
  rw [←hs] at hm
  have hj : σ i ≠ i := fun h => hm (congrArg a h)
  have hb (u : ι) (hu : σ u ≠ u) : a u^2+37*a u+9=0 := by
    apply (root_cases (ha u)).resolve_right
    intro h
    exact hu (hi ((hs u).trans (rest_orbit (a u) h)))
  have hu := hb i hj
  have hv := hb (σ i) (σ.injective.ne hj)
  have hz (k : ι) (hk : k≠i) (hd : σ k≠k) : σ i=k :=
    hi (quad_unique hu hv (hb k hd) hm (hi.ne hk))
  have hw : σ (σ i)=i := by
    by_contra h
    exact (σ.injective.ne hj) (hz _ h (σ.injective.ne (σ.injective.ne hj))).symm
  refine ⟨i,σ i,hj.symm,?_⟩
  ext k
  by_cases hk : k=i
  · rw [hk,Equiv.swap_apply_left]
  by_cases hl : k=σ i
  · rw [hl,Equiv.swap_apply_right,hw]
  rw [Equiv.swap_apply_of_ne_of_ne hk hl]
  exact Classical.byContradiction (fun h => hl (hz k hk h).symm)

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
