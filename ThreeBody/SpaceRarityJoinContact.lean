module

public import ThreeBody.SpaceRarityJoinBest
public import ThreeBody.SpaceRarityJoinLocation
public import ThreeBody.SpaceRarityJoinVerified

/-! # The polynomial vanishes at the reciprocal of the physical cutoff times eleven -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open TestZero Rarity.Opt Rarity.Arc

variable {r q x : ℝ}

lemma equations (hr : Place.Strip.Contains lower upper denom r)
    (he : Place.Strip.evaluate r P=0) (e : Expr) (h : e ∈ required) :
    e.scalar r (coord S r) (coord U r) (coord V r) = 0 := by
  have hn := (locate hr).1.ne'
  have hv (p : Place.Strip.Row) :
      Place.Strip.evaluate r p = coord p r * Place.Strip.evaluate r W :=
    (div_mul_cancel₀ _ hn).symm
  exact verified.apply he (hv S) (hv U) (hv V) hn h

theorem stationary (hr : Place.Strip.Contains lower upper denom r)
    (he : Place.Strip.evaluate r P=0) :
    Stationary r (coord S r) (coord U r) (coord V r) := by
  refine ⟨(locate hr).2,?_,?_,?_,?_⟩
  · rw [←eqn_value _ (coord S r)]
    exact equations hr he _ (.head _)
  · rw [←env_value]
    exact equations hr he _ (.tail _ (.head _))
  · exact equations hr he _ (.tail _ (.tail _ (.head _)))
  · rw [←jacobian_value]
    exact equations hr he _ (.tail _ (.tail _ (.tail _ (.head _))))

/-- Every zero in the certified interval is the same reciprocal cutoff. -/
theorem identified (hr : Place.Strip.Contains lower upper denom r)
    (he : Place.Strip.evaluate r P=0) {q x : ℝ} (h : Optimal q x) : 11/q=r :=
  ((stationary hr he).optimum h).1

/-- The polynomial condition holds at the physical threshold itself. -/
theorem contact {q x : ℝ} (h : Optimal q x) :
    Place.Strip.evaluate (11/q) P=0 := by
  obtain ⟨r,hr,he⟩ := root
  rw [identified hr he h]
  exact he

theorem scale_root {q x : ℝ} (h : Optimal q x) :
    IsAlgebraic ℚ (11/q) ∧ (minpoly ℚ (11/q)).natDegree=401 :=
  root_degree (contact h)

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
