module

public import ThreeBody.SpaceReadIsolation
public import ThreeBody.SpatialCaseProof

/-! # Checking a proposed collision interval using one rational field evaluation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

structure Seed where
  params : Params ℚ
  initial : Point

def Seed.Spec (D : Seed) (M : Masses) (e : ℝ) (A : Sphere) : Prop :=
  Represents Exact D.params M e (width M e) ∧ RelRow Exact D.initial.data A

def Seed.input (D : Seed) : Input :=
  ⟨mapParams lit D.params,fun i => lit (output D.initial.data i)⟩

variable {D : Seed} {i : Fin 3}

lemma as_literal {q : ℚ} {x : ℝ} (h : Exact q x) : Rep (lit q) x := by
  rw [←show (q:ℝ) = x from h]
  exact literal _

theorem Seed.describes (hs : D.Spec M e A) : Describes D.input M e (width M e) A :=
  ⟨⟨as_literal hs.1.inv₁,as_literal hs.1.inv₂,as_literal hs.1.inv₃,
    as_literal hs.1.c₁,as_literal hs.1.c₂,as_literal hs.1.c₃,
    as_literal hs.1.energy,as_literal hs.1.delta⟩,fun i => as_literal (hs.2.output_spec i)⟩

def rootSq (p : Point) (i : Fin 3) :=
  let u := Arithmetic.select p.data.1.1 i
  rational.dot4 u u

lemma rootSq_ok (p : Point) (i : Fin 3) :
    (rootSq p i:ℝ) = Meter.edge i p.real := by
  fin_cases i
  · exact rational_models.norm4 p.rep.p.u.one
  · exact rational_models.norm4 p.rep.p.u.two
  · exact rational_models.norm4 p.rep.p.u.three

def Seed.deriv (D : Seed) : Point :=
  ⟨vectorField rational D.params D.initial.data⟩

lemma Seed.deriv_eq (hs : D.Spec M e A) : D.deriv.real = sphereField M e A :=
  Point.exact (vectorField_spec rational_models hs.1 hs.2)

def Seed.test (D : Seed) (i : Fin 3) : Bool :=
  let p := D.initial
  let f := D.deriv
  let r := rootSq f i
  decide (rootSq p i = 0 ∧ 1/10 ≤ rootSq p (i+1) ∧ 1/10 ≤ rootSq p (i+2) ∧
    f.massSq ≤ 4*r ∧ 0 < r)

theorem Seed.isolated (hs : D.Spec M e A) (ht : D.test i = true) :
    Isolated M e i A := by
  obtain ⟨hz,hl,hr,hf,hp⟩ := of_decide_eq_true ht
  have hc (j : Fin 3) : (rootSq D.initial j:ℝ) = Meter.edge j A := by
    rw [rootSq_ok,Point.exact hs.2]
  have hd : (rootSq D.deriv i:ℝ) = Meter.edge i (sphereField M e A) := by
    rw [rootSq_ok,Seed.deriv_eq hs]
  have h₁ : 0 < ‖Meter.root i (sphereField M e A)‖^2 := by
    rw [←Meter.edge,←hd]; exact_mod_cast hp
  refine ⟨?_,?_,?_,?_,by nlinarith only [h₁,norm_nonneg (Meter.root i (sphereField M e A))]⟩
  · have h : ‖Meter.root i A‖^2 = 0 := by rw [←Meter.edge,←hc,hz,Rat.cast_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  · rw [←hc,show (1:ℝ)/10 = ((1/10:ℚ):ℝ) by norm_num,Rat.cast_le]; exact hl
  · rw [←hc,show (1:ℝ)/10 = ((1/10:ℚ):ℝ) by norm_num,Rat.cast_le]; exact hr
  have hu : Steps.sq (sphereField M e A) ≤ 4 * Meter.edge i (sphereField M e A) := by
    rw [←hd,←Seed.deriv_eq hs,←Point.sq_eq]
    exact_mod_cast hf
  have he := (Steps.sq_lower _).trans hu
  rw [Meter.edge] at he
  nlinarith only [he,norm_nonneg (Meter.root i (sphereField M e A))]

end Reading

end ThreeBody.Space
