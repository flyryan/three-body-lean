module

public import ThreeBody.SpaceEarlyGuarantee
public import ThreeBody.SpatialBurrauFinalEllipse

/-! # The two spatial calculations in exact integer units -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

namespace Early

/-- One tick is 2⁻¹⁶⁰. The same nominal positions and velocities occur
in the signed calculation and the simpler variant. -/
def ticks : ℝ := 1461501637330902918203684832716283019655932542976

def nominal : ℝ := 88552384205879407813961264014279588160952952778916

def smallest : ℝ := 588223671997479156948683909670069661030325408

structure Errors where
  clock : ℝ
  position : ℝ
  velocity : ℝ

def signed : Errors :=
  ⟨5835213032265692359126091362937540817665548,
   13924955718256878989187445784171527592881573,
   125895793560573213545991821572192118358938242⟩

def plain : Errors :=
  ⟨24638087797718866820695976994078410298163271,
   60207551471798660335321878747903721699537412,
   532073650094983640167322242626108703635490135⟩

def window (P : Triple3) (b₀ b₁ c₀ c₁ e : ℝ) : Prop :=
  |(P.2.1 0-P.1 0)*ticks-b₀| ≤ e ∧
  |(P.2.1 1-P.1 1)*ticks-b₁| ≤ e ∧
  |(P.2.2 0-P.1 0)*ticks-c₀| ≤ e ∧
  |(P.2.2 1-P.1 1)*ticks-c₁| ≤ e ∧
  |(P.2.1 2-P.1 2)*ticks| ≤ e ∧ |(P.2.2 2-P.1 2)*ticks| ≤ e

def coordinates (P : Triple3) (e : ℝ) : Prop :=
  window P
    (-2108600322979083520436081860139692655654788609718)
    (-6631678997846239930499910454816929214721553780645)
    (-2599300121154892074421780139352836223754704907849)
    (-6397820465198644174311076681519732395184825739544) e

def speeds (Z : Triple3) (e : ℝ) : Prop :=
  window Z
    (-5890231173308742863103012044468600544213726981406)
    (-3034561286579547146246538441634876115626625451633)
    2063752540001316709916697116408111897618948122742
    (-5345761988623962897033579820483619495521153141659) e

/-- Mathematical premise for the finite part. Each launch may reach the
enclosed state at a different physical time. -/
def Enclosure (r : ℝ) (e : Errors) : Prop :=
  ∀ {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3},
    Nearby r Q V → MaximalFlight masses Q V D F →
    ∃ T : ℝ, |T*ticks-nominal| ≤ e.clock ∧
      (∀ t ∈ Icc (0:ℝ) T, t ∈ D ∧ Newton.Apart (F t) (smallest/ticks)) ∧
      coordinates (F T) e.position ∧ speeds (deriv F T) e.velocity

lemma gap_floor : (1:ℝ)/2485 ≤ smallest/ticks := by norm_num [ticks,smallest]

lemma plain_time (h : |T*ticks-nominal| ≤ plain.clock) :
    T ∈ Icc (0:ℝ) (303/5) := by
  norm_num [ticks,nominal,plain,abs_le] at h
  constructor <;> linarith only [h]

lemma signed_time (h : |T*ticks-nominal| ≤ signed.clock) :
    |T-6059/100| < 4/1000000 := by
  norm_num [ticks,nominal,signed,abs_le] at h
  rw [abs_lt]
  constructor <;> linarith only [h]

end Early

end Burrau

end ThreeBody.Space
