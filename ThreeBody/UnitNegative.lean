module

public import ThreeBody.RadialFormula
public import ThreeBody.UnitTriangle

/-! # Exact times from the unit equilateral triangle with masses 1, 2, 5 -/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody.UnitTriangle
open Sundman
open Scalene (Plane)

lemma binding : masses.binding initial = 17 := by
  unfold Masses.binding
  rw [distances.1,distances.2.1,distances.2.2]
  norm_num [masses]

def radius : ℝ := √(17/8)

lemma pos : 0 < radius := by unfold radius; positivity
lemma square : radius^2 = 17/8 := sq_sqrt (by norm_num)

lemma gravity : kappa masses = 17*radius := by
  rw [at_equilateral masses (ordinary_triangle masses placement.1) placement.2,binding,size]
  rfl

def boundArc : Arc := ⟨radius,2*√2*radius,pos,by have := pos; positivity⟩
def restArc : Arc := ⟨radius/2,4*radius,half_pos pos,by have := pos; positivity⟩

lemma l_sq : boundArc.l^2 = 17 := by
  simp only [boundArc,mul_pow,square,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma key : boundArc.k = kappa masses ∧ boundArc.e = -17/2 := by
  rw [Arc.k,Arc.e,l_sq,gravity]
  unfold boundArc
  constructor <;> ring

lemma key_rest : restArc.k = kappa masses ∧ restArc.e = -17 := by
  rw [Arc.k,Arc.e,gravity]
  simp only [restArc,mul_pow,square]
  constructor <;> ring

/-- Signed rates share the same center velocity. -/
def start (b : Plane) (c : ℝ) := masses.launchAtRate initial b c

lemma centered (b : Plane) (c : ℝ) :
    masses.center (start b c) = b ∧ Radial initial (start b c) c :=
  ⟨masses.launch_center _ _ _,masses.launch_radial _ _ _⟩

lemma at_rate {c : ℝ} (hc : c = 2*√2 ∨ c = -(2*√2)) :
    c^2*masses.spread initial/2 - masses.binding initial = boundArc.e := by
  rw [size,binding,key.2]
  rcases hc with rfl|rfl <;> norm_num [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma inward_reading :
    boundArc.reading (masses.spread initial) (2*√2*masses.spread initial) =
      (π/2-1)/(2*√2) := by
  rw [size,Arc.reading]
  change radius/(2*√2*radius)*(π-2*arctan (2*√2*(17/8)/radius/(2*√2*radius))) -
    2*√2*(17/8)/(2*√2*radius)^2 = _
  rw [← square]
  have := pos
  rw [show 2*√2*radius^2/radius/(2*√2*radius) = 1 by field_simp,arctan_one]
  field_simp
  ring

lemma outward_reading :
    boundArc.reading (masses.spread initial) (-(2*√2)*masses.spread initial) =
      (3*π/2+1)/(2*√2) := by
  rw [size,Arc.reading]
  change radius/(2*√2*radius)*(π-2*arctan (-(2*√2)*(17/8)/radius/(2*√2*radius))) -
    -(2*√2)*(17/8)/(2*√2*radius)^2 = _
  rw [← square]
  have := pos
  rw [show -(2*√2)*radius^2/radius/(2*√2*radius) = -1 by field_simp,
    arctan_neg,arctan_one]
  field_simp
  ring

theorem from_rest (b : Plane) : Collapse masses initial b (π/8) (start b 0) := by
  have h := radial_launch placement.1 placement.2 key_rest.1 (c := 0)
    (by rw [binding,key_rest.2];ring) b
  rw [zero_mul,Arc.rest,Arc.half_period,Arc.elapsed_pi] at h
  have ht : 2*(restArc.a/restArc.l * π)/2 = π/8 := by
    have := pos
    unfold restArc
    dsimp
    field_simp
    ring
  rw [ht] at h
  exact h

theorem inwards (b : Plane) :
    Collapse masses initial b ((π/2-1)/(2*√2)) (start b (2*√2)) ∧
      masses.energyOf initial (start b (2*√2)) = -17/2 := by
  have he := at_rate (Or.inl rfl)
  rw [← inward_reading]
  exact ⟨radial_launch placement.1 placement.2 key.1 he b,
    (masses.launch_energy _ _ _).trans (he.trans key.2)⟩

theorem outwards (b : Plane) :
    Collapse masses initial b ((3*π/2+1)/(2*√2)) (start b (-(2*√2))) ∧
      masses.energyOf initial (start b (-(2*√2))) = -17/2 := by
  have he := at_rate (Or.inr rfl)
  rw [← outward_reading]
  exact ⟨radial_launch placement.1 placement.2 key.1 he b,
    (masses.launch_energy _ _ _).trans (he.trans key.2)⟩

end ThreeBody.UnitTriangle
