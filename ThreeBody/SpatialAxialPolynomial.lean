module

public import ThreeBody.SpatialAxialScale

/-! # A rational lower bound for the range of the mass-ratio test -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)

namespace Axial

/-- After factoring 1-v, the comparison at q=6.719 is a polynomial
of degree ten. The next six identities expand it in nonnegative
terms on adjacent intervals. All endpoints and coefficients are exact. -/
def endpointPoly (v : ℝ) :=
  27*(1+v) + 27*(6719/1000)*(1+v+v^2)*(1+v^2) -
    4*(6719/1000)^3*v^2*(1+v+v^2)*(1-v^3)^2

set_option maxHeartbeats 600000 in
private lemma section0 (v : ℝ) (hl : 0 ≤ v) (hr : v ≤ 1/2) : 0 ≤ endpointPoly v := by
  have h₁ : 0 ≤ 2*v-0 := by linarith
  have h₂ : 0 ≤ 1-2*v := by linarith
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<256000000000)
  have hh : 256000000000*endpointPoly v =
      53353728000000*(1-2*v)^10 +
      560214144000000*(2*v-0)*(1-2*v)^9 +
      2586578177802496*(2*v-0)^2*(1-2*v)^8 +
      6894342703321216*(2*v-0)^3*(1-2*v)^7 +
      11673404713229248*(2*v-0)^4*(1-2*v)^6 +
      12985179834119104*(2*v-0)^5*(1-2*v)^5 +
      9458756433999328*(2*v-0)^6*(1-2*v)^4 +
      4347017527975792*(2*v-0)^7*(1-2*v)^3 +
      1161827521987540*(2*v-0)^8*(1-2*v)^2 +
      155387130010522*(2*v-0)^9*(1-2*v) +
      7917435415063*(2*v-0)^10 := by
    unfold endpointPoly
    ring
  rw [hh]
  positivity

set_option maxHeartbeats 600000 in
private lemma section1 (v : ℝ) (hl : 1/2 ≤ v) (hr : v ≤ 9/16) : 0 ≤ endpointPoly v := by
  have h₁ : 0 ≤ 16*v-8 := by linarith
  have h₂ : 0 ≤ 9-16*v := by linarith
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<274877906944000000000)
  have hh : 274877906944000000000*endpointPoly v =
      8501281543971942694912*(9-16*v)^10 +
      74783709819231476383744*(16*v-8)*(9-16*v)^9 +
      292502742776821357477888*(16*v-8)^2*(9-16*v)^8 +
      668599201151909732810752*(16*v-8)^3*(9-16*v)^7 +
      986724923590021477826560*(16*v-8)^4*(9-16*v)^6 +
      979494072939900017311744*(16*v-8)^5*(9-16*v)^5 +
      659854439894879517122560*(16*v-8)^6*(9-16*v)^4 +
      296479185323967495282688*(16*v-8)^7*(9-16*v)^3 +
      84540101303330775212224*(16*v-8)^8*(9-16*v)^2 +
      13726544243625199786464*(16*v-8)^9*(9-16*v) +
      959224369305522248289*(16*v-8)^10 := by
    unfold endpointPoly
    ring
  rw [hh]
  positivity

set_option maxHeartbeats 600000 in
private lemma section2 (v : ℝ) (hl : 9/16 ≤ v) (hr : v ≤ 19/32) : 0 ≤ endpointPoly v := by
  have h₁ : 0 ≤ 32*v-18 := by linarith
  have h₂ : 0 ≤ 19-32*v := by linarith
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<281474976710656000000000)
  have hh : 281474976710656000000000*endpointPoly v =
      982245754168854782247936*(19-32*v)^10 +
      7705695659796719443049472*(32*v-18)*(19-32*v)^9 +
      26216774731311844232893696*(32*v-18)^2*(19-32*v)^8 +
      50300143049126203321947136*(32*v-18)^3*(19-32*v)^7 +
      59040080248057459031174272*(32*v-18)^4*(19-32*v)^6 +
      42684989373708101725523584*(32*v-18)^5*(19-32*v)^5 +
      17800552315240037911586848*(32*v-18)^6*(19-32*v)^4 +
      3379353446065202942502208*(32*v-18)^7*(19-32*v)^3 +
      20732826670976028465844*(32*v-18)^8*(19-32*v)^2 +
      25542305975838133246588*(32*v-18)^9*(19-32*v) +
      35337959222590250907433*(32*v-18)^10 := by
    unfold endpointPoly
    ring
  rw [hh]
  positivity

set_option maxHeartbeats 600000 in
private lemma section3 (v : ℝ) (hl : 19/32 ≤ v) (hr : v ≤ 5/8) : 0 ≤ endpointPoly v := by
  have h₁ : 0 ≤ 32*v-19 := by linarith
  have h₂ : 0 ≤ 20-32*v := by linarith
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<281474976710656000000000)
  have hh : 281474976710656000000000*endpointPoly v =
      35337959222590250907433*(20-32*v)^10 +
      681216878475966884902072*(32*v-19)*(20-32*v)^9 +
      5921803979172134793365200*(32*v-19)^2*(20-32*v)^8 +
      27198720573836363196578304*(32*v-19)^3*(20-32*v)^7 +
      74382794029616529411998208*(32*v-19)^4*(20-32*v)^6 +
      129816269611970673488449536*(32*v-19)^5*(20-32*v)^5 +
      149180720655648663397933056*(32*v-19)^6*(20-32*v)^4 +
      112900206756171310574469120*(32*v-19)^7*(20-32*v)^3 +
      54333302097044839891009536*(32*v-19)^8*(20-32*v)^2 +
      15110098168413608159477760*(32*v-19)^9*(20-32*v) +
      1852553268162861229670400*(32*v-19)^10 := by
    unfold endpointPoly
    ring
  rw [hh]
  positivity

set_option maxHeartbeats 600000 in
private lemma section4 (v : ℝ) (hl : 5/8 ≤ v) (hr : v ≤ 3/4) : 0 ≤ endpointPoly v := by
  have h₁ : 0 ≤ 8*v-5 := by linarith
  have h₂ : 0 ≤ 6-8*v := by linarith
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<268435456000000000)
  have hh : 268435456000000000*endpointPoly v =
      1766732471621381025*(6-8*v)^10 +
      30696173414696339460*(8*v-5)*(6-8*v)^9 +
      222814168855177739076*(8*v-5)^2*(6-8*v)^8 +
      896115995280897831360*(8*v-5)^3*(6-8*v)^7 +
      2241399969032786005536*(8*v-5)^4*(6-8*v)^6 +
      3684747736317106118016*(8*v-5)^5*(6-8*v)^5 +
      4066445667751570608768*(8*v-5)^6*(6-8*v)^4 +
      2993360439492566989824*(8*v-5)^7*(6-8*v)^3 +
      1413083124450922159360*(8*v-5)^8*(6-8*v)^2 +
      387631864307613484032*(8*v-5)^9*(6-8*v) +
      47042545947473875968*(8*v-5)^10 := by
    unfold endpointPoly
    ring
  rw [hh]
  positivity

set_option maxHeartbeats 600000 in
private lemma section5 (v : ℝ) (hl : 3/4 ≤ v) (hr : v ≤ 1) : 0 ≤ endpointPoly v := by
  have h₁ : 0 ≤ 4*v-3 := by linarith
  have h₂ : 0 ≤ 4-4*v := by linarith
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<262144000000000)
  have hh : 262144000000000*endpointPoly v =
      45939986276829957*(4-4*v)^10 +
      621106103329091124*(4*v-3)*(4-4*v)^9 +
      3684026302655742448*(4*v-3)^2*(4-4*v)^8 +
      12638180888505675648*(4*v-3)^3*(4-4*v)^7 +
      27794859729491483136*(4*v-3)^4*(4-4*v)^6 +
      40962799130102249472*(4*v-3)^5*(4-4*v)^5 +
      40949397724750368768*(4*v-3)^6*(4-4*v)^4 +
      27374368159873253376*(4*v-3)^7*(4-4*v)^3 +
      11673235550378852352*(4*v-3)^8*(4-4*v)^2 +
      2850499067904000000*(4*v-3)^9*(4-4*v) +
      299493752832000000*(4*v-3)^10 := by
    unfold endpointPoly
    ring
  rw [hh]
  positivity

lemma endpoint_nonneg (v : ℝ) (hl : 0 ≤ v) (hr : v ≤ 1) : 0 ≤ endpointPoly v := by
  rcases le_total v (1/2) with h0|h0
  · exact section0 v hl h0
  rcases le_total v (9/16) with h1|h1
  · exact section1 v h0 h1
  rcases le_total v (19/32) with h2|h2
  · exact section2 v h1 h2
  rcases le_total v (5/8) with h3|h3
  · exact section3 v h2 h3
  rcases le_total v (3/4) with h4|h4
  · exact section4 v h3 h4
  exact section5 v h4 hr

end Axial

end ThreeBody.Space.Tidal.LongRange.Impact
