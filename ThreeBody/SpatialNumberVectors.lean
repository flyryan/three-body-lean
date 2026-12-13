module

public import ThreeBody.SpatialMemo
public import ThreeBody.SpatialDirectProgram

/-! # Spatial vectors of computable coordinates -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

abbrev Point := Tri Number
abbrev Trio := Bodies Point
abbrev Spinor := Quad Number

noncomputable def vec (p : Point) : E := !₂[p.x.val,p.y.val,p.z.val]

noncomputable def points (q : Trio) : Triple3 := (vec q.1,vec q.2.1,vec q.2.2)

noncomputable def four (p : Spinor) : U := !₂[p.a.val,p.b.val,p.c.val,p.d.val]

theorem relate (p : Point) : Rel3 Value p (vec p) := ⟨rfl,rfl,rfl⟩

theorem relate4 (p : Spinor) : Rel4 Value p (four p) := ⟨rfl,rfl,rfl,rfl⟩

lemma vec_eq {p : Point} {x : E} (h : Rel3 Value p x) : vec p = x := by
  ext i
  fin_cases i
  · exact h.x
  · exact h.y
  · exact h.z

lemma four_eq {p : Spinor} {u : U} (h : Rel4 Value p u) : four p = u := by
  ext i
  fin_cases i
  · exact h.a
  · exact h.b
  · exact h.c
  · exact h.d

def origin : Point := ⟨known 0,known 0,known 0⟩
def sum3 (p q : Point) := numbers.plus3 p q
def diff3 (p q : Point) : Point := ⟨p.x.minus q.x,p.y.minus q.y,p.z.minus q.z⟩
def scaled (a : Number) (p : Point) := numbers.scale3 a p
def opposite (p : Point) := diff3 origin p
def distance (p : Point) := (numbers.dot3 p p).root
def normSq (u : Spinor) := numbers.dot4 u u
def canonical (u : Spinor) (p : Point) :=
  numbers.scale4 (known 2) (numbers.transpose u p)

@[simp] lemma vec_origin : vec origin = 0 :=
  vec_eq ⟨number_model.zero,number_model.zero,number_model.zero⟩

@[simp] lemma vec_sum3 (p q : Point) : vec (sum3 p q) = vec p + vec q :=
  vec_eq (number_model.plus3 (relate _) (relate _))

@[simp] lemma vec_diff3 (p q : Point) : vec (diff3 p q) = vec p - vec q :=
  vec_eq ⟨Number.val_minus _ _,Number.val_minus _ _,Number.val_minus _ _⟩

@[simp] lemma vec_scaled (a : Number) (p : Point) : vec (scaled a p) = a.val • vec p :=
  vec_eq (number_model.scale3 rfl (relate p))

@[simp] lemma vec_opposite (p : Point) : vec (opposite p) = -vec p := by
  simp [opposite]

@[simp] lemma val_dot3 (p q : Point) : (numbers.dot3 p q).val = ⟪vec p,vec q⟫ :=
  number_model.dot3 (relate p) (relate q)

@[simp] lemma val_distance (p : Point) : (distance p).val = ‖vec p‖ := by
  simp [distance]

@[simp] lemma val_normSq (u : Spinor) : (normSq u).val = ‖four u‖^2 :=
  number_model.norm4 (relate4 u)

@[simp] lemma four_canonical (u : Spinor) (p : Point) :
    four (canonical u p) = canon (four u) (vec p) :=
  four_eq (number_model.scale4 number_model.two (number_model.transpose (relate4 u) (relate p)))

end ThreeBody.Space.Enclosures
