module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterSlopeDigits

/-! # Physical feasibility with opposite inner energies -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Program
namespace ProofBox
open Enclosures
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat
namespace Cluster

namespace Slope

open Lift
variable {x : Point 9}

noncomputable def one (x : Point 9) : Data :=
  ⟨1,x 1,x 2,x 6,x 7,x 4,x 5,x 0+2/9,x 0,-9/50,2419/10000⟩

noncomputable def two (x : Point 9) : Data :=
  ⟨1,x 1,x 3,x 6,x 8,x 4+2*x 1*x 5,-x 5,x 0+2/9,x 0,-9/50,2419/10000⟩

lemma lead_input (x : Point 9) : lead x=input (one x) := by
  norm_num [lead,input,one,num,Engine.sub,Engine.add,Engine.byNat]

lemma follow_input (x : Point 9) : follow x=input (two x) := by
  norm_num [follow,input,two,num,Engine.sub,Engine.add,Engine.mul,Engine.byNat]

lemma low_eq (x : Point 9) (hn : n<10) :
    (one x).coefficient n=(two x).coefficient n := by
  interval_cases n <;> first | rfl | norm_num [Data.coefficient,Data.c6,Data.c8,Data.c9,
    one,two]
  ring

lemma eleven (x : Point 9) :
    (one x).coefficient 11=(two x).coefficient 11 := rfl

structure Bounds (x : Point 9) : Prop where
  single : 18009/1000 < x 0 ∧ x 0 < 18010/1000
  cusp : 244/1000 < x 1 ∧ x 1 < 245/1000
  u : 18/100 < x 2 ∧ x 2 < 19/100
  z : 1/100 < x 3 ∧ x 3 < 2/100
  speed : 1171/100 < x 4 ∧ x 4 < 1172/100
  shift : 189/100 < x 5 ∧ x 5 < 190/100
  rate : 112/1000 < x 6 ∧ x 6 < 113/1000
  first : 5/100 < x 7 ∧ x 7 < 6/100
  second : 4/100 < x 8 ∧ x 8 < 5/100

theorem Root.bounds (j : Root x) : Bounds x := by
  constructor
  · have h := j.coordinates 0
    norm_num [reached,floors,Matrix.cons_val] at h
    constructor <;> linarith only [h]
  · have h := j.coordinates 1
    norm_num [reached,floors,Matrix.cons_val] at h
    constructor <;> linarith only [h]
  · have h := j.coordinates 2
    norm_num [reached,floors,Matrix.cons_val] at h
    constructor <;> linarith only [h]
  · have h := j.coordinates 3
    norm_num [reached,floors,Matrix.cons_val] at h
    constructor <;> linarith only [h]
  · have h := j.coordinates 4
    norm_num [reached,floors,Matrix.cons_val] at h
    constructor <;> linarith only [h]
  · have h := j.coordinates 5
    norm_num [reached,floors,Matrix.cons_val] at h
    constructor <;> linarith only [h]
  · have h := j.coordinates 6
    norm_num [reached,floors,Matrix.cons_val] at h
    constructor <;> linarith only [h]
  · have h := j.coordinates 7
    norm_num [reached,floors,Matrix.cons_val] at h
    constructor <;> linarith only [h]
  · have h := j.coordinates 8
    norm_num [reached,floors,Matrix.cons_val] at h
    constructor <;> linarith only [h]

namespace Root
variable (j : Root x)
include j

theorem signs : 0<x 0 ∧ 0<x 1 ∧ 0<x 4 ∧ 0<x 5 := by
  have s := j.bounds
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [s.single,s.cusp,s.speed,s.shift]

lemma relation : (x 0+2/9)*(2419/10000) = x 1*x 0 := by
  have hb := j.exact_eq 0
  rw [system,ite_eq_left rfl,lead_input] at hb
  apply sub_eq_zero.mp
  simpa only [balance,input,one,Engine.sub,Engine.mul] using hb

end Root

lemma gram {u v p y : ℝ} (hu : 0<u ∧ u<1/4)
    (hp : 0<p ∧ p<1/4) (hy : 0<y ∧ y<1/4) (hv : 10<v) :
    u^2 ≤ 1 ∧ p^2<v ∧ (y-p*u)^2<(1-u^2)*(v-p^2) := by
  have hu' : u^2<1/16 := by nlinarith only [hu]
  have hp' : p^2<1/16 := by nlinarith only [hp]
  have hm : p*u<1/16 := by nlinarith only [mul_lt_mul_of_pos_left hu.2 hp.1,hp]
  have hs : (y-p*u)^2<1/16 := by nlinarith only [mul_pos hp.1 hu.1,hm,hy]
  refine ⟨by linarith,by linarith,hs.trans ?_⟩
  nlinarith only [mul_pos (sub_pos.mpr hu') (sub_pos.mpr hp'),hu',hp',hv,
    mul_pos (sub_pos.mpr hu') (sub_pos.mpr hv)]

theorem Root.strict (j : Root x) :
    (one x).p^2 < (one x).V ∧ (two x).p^2 < (two x).V := by
  obtain ⟨_,h₁,_,h₅⟩ := j.signs
  have h := j.bounds
  have hq : x 6^2<x 4 := by nlinarith only [h.rate,h.speed]
  exact ⟨hq,lt_add_of_lt_of_nonneg hq (by positivity)⟩

theorem Root.allowed (j : Root x) : Possible (one x) ∧ Possible (two x) := by
  have s := j.bounds
  obtain ⟨h₀,h₁,_,h₅⟩ := j.signs
  have hp : 0<x 6 ∧ x 6<1/4 := by constructor <;> linarith only [s.rate]
  constructor
  · obtain ⟨hz,hv,hg⟩ := gram (u:=x 2) (v:=x 4) (y:=x 7)
      (by constructor <;> linarith only [s.u]) hp
      (by constructor <;> linarith only [s.first]) (by linarith only [s.speed])
    refine ⟨one_pos,h₁,h₀,lt_add_of_pos_right _ (by norm_num : (0:ℝ)<2/9),
      ?_,?_,hz,hv.le,hg.le⟩
    · simpa only [one,one_mul] using j.relation
    norm_num [one]
  obtain ⟨hz,hv,hg⟩ := gram (u:=x 3) (v:=x 4+2*x 1*x 5) (y:=x 8)
    (by constructor <;> linarith only [s.z]) hp
    (by constructor <;> linarith only [s.second])
    (lt_add_of_lt_of_nonneg (by linarith only [s.speed]) (by positivity))
  refine ⟨one_pos,h₁,h₀,lt_add_of_pos_right _ (by norm_num : (0:ℝ)<2/9),
    ?_,?_,hz,hv.le,hg.le⟩
  · simpa only [two,one_mul] using j.relation
  norm_num [two]

end Slope

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
