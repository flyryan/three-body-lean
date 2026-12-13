module

public import ThreeBody.SpaceReadExact

/-! # Exact masses, gravity, energy, width and all twenty-six starting entries -/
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
open Examples

def null4 : Quad ℚ := ⟨0,0,0,0⟩
def high : Quad ℚ := ⟨1,1,0,0⟩
def low : Quad ℚ := ⟨0,0,1,1⟩
def contact : Quad ℚ := ⟨11/20,11/10,11/5,11/10⟩
def highRate : Quad ℚ := ⟨1/4,1/4,3/4,-1/4⟩
def lowRate : Quad ℚ := ⟨1/4,-3/4,1/4,1/4⟩

lemma null4_eq : Rel4 Exact null4 0 := by constructor <;> norm_num [Exact,null4]
lemma high_eq : Rel4 Exact high Examples.up := by constructor <;> norm_num [Exact,high,Examples.up]
lemma low_eq : Rel4 Exact low down := by constructor <;> norm_num [Exact,low,down]
lemma contact_eq : Rel4 Exact contact hit := by constructor <;> norm_num [Exact,contact,hit]
lemma highRate_eq : Rel4 Exact highRate upRate := by constructor <;> norm_num [Exact,highRate,upRate]
lemma lowRate_eq : Rel4 Exact lowRate downRate := by constructor <;> norm_num [Exact,lowRate,downRate]

def scaledSeed (a : Params ℚ) (p : Block ℚ) : Seed :=
  ⟨a,⟨rational.scaleBlock (4/15) p,0,4/15⟩⟩

lemma scaledSeed_spec {a : Params ℚ} {p : Block ℚ} {x : Phase}
    (hp : Represents Exact a M e (width M e)) (hx : RelBlock Exact p x)
    (hh : height x 0 = 4/15) :
    (scaledSeed a p).Spec M e (pack x 0) := by
  have he : Exact (4/15:ℚ) ((4/15):ℝ) := by norm_num [Exact]
  rw [pack,hh]
  refine ⟨hp,rational_models.scaleBlock he hx,?_,he⟩
  change Exact 0 ((4/15:ℝ)*0)
  norm_num [Exact]

def binary₁ : Seed :=
  scaledSeed ⟨1,1/2,1/5,363/256,1815/256,1815/512,-2,1/322616⟩
    ((null4,high,low),(contact,highRate,lowRate))

def binary₂ : Seed :=
  scaledSeed ⟨1,1/2,1/5,847/6400,847/1280,847/2560,0,5/289272⟩
    ((low,null4,high),(lowRate,contact,highRate))

def binary₃ : Seed :=
  scaledSeed ⟨1,1/2,1/5,363/800,363/160,363/320,3,5/876224⟩
    ((high,low,null4),(highRate,lowRate,contact))

theorem binary₁_spec : binary₁.Spec masses₁ (-2) (pack first 0) := by
  refine scaledSeed_spec ?_ ?_ first_size.2
  · constructor <;>
      norm_num [Exact,width,fieldWeight,c₁,c₂,c₃,masses₁,max_def]
  · exact ⟨⟨null4_eq,high_eq,low_eq⟩,
      ⟨contact_eq,highRate_eq,lowRate_eq⟩⟩

theorem binary₂_spec : binary₂.Spec masses₂ 0 (pack second 0) := by
  refine scaledSeed_spec ?_ ?_ second_size.2
  · constructor <;>
      norm_num [Exact,width,fieldWeight,c₁,c₂,c₃,masses₂,max_def]
  · exact ⟨⟨low_eq,null4_eq,high_eq⟩,
      ⟨lowRate_eq,contact_eq,highRate_eq⟩⟩

theorem binary₃_spec : binary₃.Spec masses₃ 3 (pack third 0) := by
  refine scaledSeed_spec ?_ ?_ third_size.2
  · constructor <;>
      norm_num [Exact,width,fieldWeight,c₁,c₂,c₃,masses₃,max_def]
  · exact ⟨⟨high_eq,low_eq,null4_eq⟩,
      ⟨highRate_eq,lowRate_eq,contact_eq⟩⟩

end Reading

end ThreeBody.Space
