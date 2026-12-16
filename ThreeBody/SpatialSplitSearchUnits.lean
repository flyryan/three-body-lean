module

public import ThreeBody.SpatialSplitSearchTrace
public import ThreeBody.SpatialMassInputsUnits

/-! # Every recorded order is correct in arbitrary mass units -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace SplitSearch
open Rarity.Arc Rarity.MassBand Rarity.MassProbe
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}
variable {L H P U A B J : ℕ}

open ThreeBody.Space.RootSigns.Classify (order)
variable {α : ℚ}

lemma scaled_order (hw : 0<w)
    (ha : M.m₁=(α:ℝ)*w) (hb : M.m₂=(j:ℝ)*w) (hc : M.m₃=((n-j:ℕ):ℝ)*w) :
    price M (order α (j:ℚ) ((n-j:ℕ):ℚ)) := by
  intro z
  refine ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prescribed.units hw ?_ ?_ ?_ z
  · rwa [mul_comm]
  · simpa using hb.trans (mul_comm _ _)
  simpa using hc.trans (mul_comm _ _)

lemma equivalent (hn : 2≤n) (ha : (n:ℝ)≤α) (hg : 0<G) (hw : 0<w) (hl : 0<j) (hu : j≤n/2) :
    Possible G ((α:ℝ)/n) w n j ↔ query α n j=true := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hj : 0<n-j := by omega
  have hx := hp.trans_le ha
  have hr : (α:ℝ)/n*(n*w)=α*w := by rw [←mul_assoc,div_mul_cancel₀ _ hp.ne']
  rw [Possible,hr,exact_query]
  constructor
  · rintro ⟨_,M,_,h₁,h₂,h₃,h₄⟩
    exact unique_order (scaled_order hw h₁ h₂ h₃) h₄
  intro ho
  let T : Masses := ⟨(α:ℝ)*w,(j:ℝ)*w,((n-j:ℕ):ℝ)*w,G,
    by positivity,by positivity,by positivity,hg⟩
  refine ⟨by omega,T,rfl,rfl,rfl,rfl,?_⟩
  exact ho ▸ scaled_order (M:=T) (α:=α) (n:=n) (j:=j) hw rfl rfl rfl

end SplitSearch
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
