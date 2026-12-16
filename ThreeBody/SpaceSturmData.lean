module

public import ThreeBody.SpaceSturmShapes

/-! # Shared expressions at all roots of the eliminant -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Classify
open Residue

/-- Values shared by all the subsequent sign tests. -/
structure Data (p : Row) where
  radius : Residue p
  kt : Residue p
  center : Residue p
  spread : Residue p
  diff : Residue p
  pace : Residue p
  load : Residue p

/-- Compute a single inverse of the determinant on the root set. -/
def data (p : Row) (k r : ℚ) : Data p :=
  let kt := (lit k : Residue p)*coord
  let d := (⟨coeffD k⟩ : Residue p)⁻¹
  let a := (⟨coeffL k r⟩ : Residue p)*d
  let b := (⟨coeffS k r⟩ : Residue p)*d
  let pace := part3 a b coord kt / 7082460
  let load := (1+lit r/11)^2*(kt-coord)^2*a*coord*b
  ⟨lit r,kt,a,b,coord*b,pace,load⟩

variable {p : Row} {x k r : ℝ} {z : Data p}

structure Fits (z : Data p) (k r x : ℝ) : Prop where
  root : x∈Row.zeros p
  radius : read x z.radius = r
  kt : read x z.kt = k*x
  center : read x z.center = Locator.meanSq k r x
  spread : read x z.spread = Locator.quotient k r x
  diff : read x z.diff = Locator.diffSq k r x
  pace : read x z.pace = Locator.pace k r x
  load : read x z.load = Locator.loadSq k r x

lemma coeff_values (p : Row) (k r : ℚ) (x : ℝ) :
    read x (⟨coeffD k⟩ : Residue p) = Locator.det (k:ℝ) x ∧
    read x (⟨coeffL k r⟩ : Residue p) = Locator.large (k:ℝ) (r:ℝ) x ∧
    read x (⟨coeffS k r⟩ : Residue p) = Locator.small (k:ℝ) (r:ℝ) x := by
  simp only [Residue.read,coeffD_eq,coeffL_eq,coeffS_eq]
  simp [Locator.det,Locator.large,Locator.small]

theorem data_ok (hx : x∈Row.zeros p) (k r : ℚ) : Fits (data p k r) k r x := by
  obtain ⟨hd,hl,hs⟩ := coeff_values p k r x
  have ha : read x (data p k r).center = Locator.meanSq k r x := by
    dsimp only [data]
    rw [read_mul hx,read_inv hx,hl,hd,Locator.meanSq,div_eq_mul_inv]
  have hb : read x (data p k r).spread = Locator.quotient k r x := by
    dsimp only [data]
    rw [read_mul hx,read_inv hx,hs,hd,Locator.quotient,div_eq_mul_inv]
  have ht : read x (data p k r).kt=(k:ℝ)*x := by
    dsimp only [data]
    rw [read_mul hx,read_lit,read_coord]
  refine ⟨hx,read_lit _ _,ht,ha,hb,?_,?_,?_⟩
  · change read x (coord*(data p k r).spread)=_
    rw [read_mul hx,read_coord,hb,Locator.square]
  · let w := data p k r
    change read x (part3 w.center w.spread coord w.kt/7082460)=_
    rw [read_div hx,part3_ok hx,read_many,ha,hb,ht,read_coord,Locator.pace]
  · let w := data p k r
    change read x ((1+lit r/11)^2*(w.kt-coord)^2*w.center*coord*w.spread)=_
    simp only [read_mul hx,read_pow hx,read_sub,read_add,read_div hx,read_one,read_lit,
      read_coord]
    rw [read_many,ha,hb,ht,Locator.loadSq]

end Classify

end ThreeBody.Space.RootSigns
