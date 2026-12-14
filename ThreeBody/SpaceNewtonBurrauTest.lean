module

public import ThreeBody.SpaceNewtonBurrauScan
public import ThreeBody.SpaceNewtonEventResult

/-! # Fixed parameters and the compact endpoint for the Pythagorean rest launch. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Burrau
open Search Enclosures
variable {L : Law} {δ γ d₀ : ℚ} {B₀ B₁ B₂ : Box} {g : Panel} {gs : List Panel}

/-- The input radii are included in the computation. No previous forecast
or numerical ejection data enter the release. -/
def noise : ℚ := 1/(2:ℚ)^1300

def model : Law := ⟨3,4,5⟩
def launch : Box := { origin (TestFlight.problem 0) with eq := 2*noise, ev := 2*noise }

def terminal : Box := ⟨72,
  (![805330/100000,2358789/100000,0],![-220716/100000,-793476/100000,0],
    ![-306626/100000,-780493/100000,0]),
  (![55701/100000,165452/100000,0],![91872/100000,-93456/100000,0],
    ![-106918/100000,-24507/100000,0]),1/10000,1/10000⟩

def test (gs : List Panel) : Bool :=
  accept model (7*noise) (1/2500) launch terminal gs

lemma model_ok : model.Matches Seven.masses := by
  norm_num [model,Law.Matches,Seven.masses]

lemma noise_nonneg : 0 ≤ noise := by unfold noise; positivity

lemma nearby : Tight.Nearby model (7*noise) Seven.masses := by
  simp only [Tight.Nearby,model_ok.1,model_ok.2.1,model_ok.2.2,sub_self,abs_zero]
  have h := noise_nonneg
  exact ⟨by exact_mod_cast (show (0:ℚ) ≤ 7*noise by positivity),
    by exact_mod_cast (show (0:ℚ) ≤ 7*noise by positivity),
    by exact_mod_cast (show (0:ℚ) ≤ 7*noise by positivity)⟩

lemma at_launch (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 0) D F) :
    At launch D F := by
  have H' := (TestFlight.flight_iff 0 D F).mpr (by simpa using H)
  have ha := at_origin H'
  have hh : 0 ≤ ((2*noise:ℚ):ℝ) := by
    have := noise_nonneg
    exact_mod_cast (show (0:ℚ) ≤ 2*noise by positivity)
  refine ⟨ha.mem,ha.ordinary,ha.close.1.trans ?_,ha.close.2.trans ?_⟩
  all_goals change ((0:ℚ):ℝ) ≤ ((2*noise:ℚ):ℝ); rw [Rat.cast_zero]; exact hh

end Burrau

end Newton

end ThreeBody.Space
