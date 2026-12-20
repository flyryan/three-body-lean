module

public import ParabolicEscape.Orbit

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}

structure Outline (K:ℝ) (D U A B:Chart) (F:Chart→Chart) : Prop where
  pos : 0<K
  norm : 9*‖D‖=2*K^3
  straight : U 0=0
  first : A 0=K
  zero : B 0=0
  tide : F U 0=0
  lead : (-2/9:ℝ) • A = (K^2)⁻¹ • D
  scale : ∀ (c:ℝ),0<c → ∀ x, F (c • x)=(c^2)⁻¹ • F x
  flat : Flat F U A

lemma close_force (p:0<K) (w:0<K+s^7*x 0)
    (a:(-2/9:ℝ) • A = (K^2)⁻¹ • D) :
    (-2/9*s^8) • A + s^15 • close K D s x =
      (s^8/(K+s^7*x 0)^2) • D := by
  rw [mul_comm, mul_smul,a,close,smul_smul,smul_smul,←add_smul]
  congr 1
  unfold gain
  field_simp
  ring

variable (g:Outline K D U A B F)

include g
theorem gap (p:0<t) :
    age t^4 * (orbit U A B (F U) h t) 0 = K + age t^7 * h (age t) 0 := by
  simp only [orbit, leftover,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    g.straight,g.first,g.zero,g.tide]
  linear_combination K * (age_times p)

theorem outer_force (p:0<t) :
    age t^12 • F U + age t^15 • effect F U A B (F U) (age t) (h (age t)) =
      F (orbit U A B (F U) h t) := by
  have P:=age_pos p
  rw [effect,←scaled p,g.scale _ (by positivity),smul_smul,
     show age t^15*(age t^3)⁻¹=age t^12 by field_simp,
     ←smul_add, add_sub_cancel,smul_smul,←pow_mul,
     mul_inv_cancel₀ (by positivity),one_smul]

theorem pull (b:UnitPath h) (p:0<t) (l:|age t|^7≤K/100) :
    0<(orbit U A B (F U) h t) 0 ∧
    (-2/9*age t^8) • A + age t^12 • F U +
      age t^15 • combined K D F U A B (age t) (h (age t)) =
      ((orbit U A B (F U) h t 0)^2)⁻¹ • D + F (orbit U A B (F U) h t) := by
  have e:=gap (h:=h) g p
  have q:=age_pos p
  have w:0<K+age t^7*h (age t) 0:=(safe g.pos l (b.2 _)).2.2
  have r:0<orbit U A B (F U) h t 0:=pos_of_mul_pos_right (e.symm ▸ w) (by positivity : 0≤age t^4)
  refine ⟨r,?_⟩
  rw [combined,smul_add,add_add_add_comm,close_force g.pos w g.lead,outer_force g p,←e]
  congr 2
  field_simp

end ParabolicEscape
