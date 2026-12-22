import RadialFrame

/-! Actual measurements. The second entry for an edge is one
half the physical time derivative of its squared length. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial MvPolynomial Restriction

local instance edgeCount : Fintype Edge where
  elems := {.x,.y,.z}
  complete := by intro i;cases i <;> simp
lemma card : Fintype.card Edge=3 := by decide

def side (e : Edge) := edgeP e ⋆₃ edgeP e
def rate (e : Edge) := edgeP e ⋆₃ edgeV e
def single (e : Edge) := cons (rate e) side
def all := cons (rate .z) (cons (rate .y) (single .x))

def squares (r : Snapshot) (e : Edge) := dist r.1.pair e ^ 2
def radial (r : Snapshot) (e : Edge) := edgeAt r.1.pair e ⋆₃ edgeAt r.2.pair e
def four (e : Edge) (r : Snapshot) := cons (radial r e) (squares r)
def six (r : Snapshot) := cons (radial r .z) (cons (radial r .y) (four .x r))

lemma zcol : edgeP .z=Xcol+Ycol := by rw [←position_edge];rfl
lemma zvel : edgeV .z=edgeV .x+edgeV .y := rfl

variable {m : Data} {r : Snapshot}

lemma side_read (g : m.Valid r) (e) : observe (relative r) (side e)=squares r e := by
  have v : observe (relative r)=atState (r.1.admissible.mpr g.1) r.2.pair := sample_eq _ _
  rw [side,v,map_dot,at_q,squares,pow_two,dist_sq,square_at]

lemma rate_read (g : m.Valid r) (e) : observe (relative r) (rate e)=radial r e := by
  have v : observe (relative r)=atState (r.1.admissible.mpr g.1) r.2.pair := sample_eq _ _
  rw [rate,v,map_dot,at_q,at_v,radial]

lemma four_read (g : m.Valid r) (e) : observe (relative r) ∘ single e=four e r := by
  funext i
  cases i with
  | none => exact rate_read g _
  | some i => exact side_read g _

lemma six_read (g : m.Valid r) : observe (relative r) ∘ all=six r := by
  funext i
  rcases i with _|(_|(_|e))
  · exact rate_read g .z
  · exact rate_read g .y
  · exact rate_read g .x
  exact side_read g e

lemma time (m : Data) (e) : m.derivative (side e)=2*rate e := by
  rw [side,dif_sq m.law,m.dpos,rate]

lemma intrinsic {i j : Fin 4} : Shape.list i ⋆₃ Shape.list j∈Shape.ring :=
  Shape.pair.dot _ (Shape.member i) _ (Shape.member j)

lemma side_mem (e) : side e∈Shape.ring := by
  cases e with
  | x => exact intrinsic (i:=0) (j:=0)
  | y => exact intrinsic (i:=1) (j:=1)
  | z =>
    rw [side,zcol,add_dot,dot_add,dot_add]
    exact Shape.ring.add_mem
      (Shape.ring.add_mem (intrinsic (i:=0) (j:=0)) (intrinsic (i:=0) (j:=1)))
      (Shape.ring.add_mem (intrinsic (i:=1) (j:=0)) (intrinsic (i:=1) (j:=1)))

lemma rate_mem (e) : rate e∈Shape.ring := by
  cases e with
  | x => exact intrinsic (i:=0) (j:=2)
  | y => exact intrinsic (i:=1) (j:=3)
  | z =>
    rw [rate,zcol,zvel,add_dot,dot_add,dot_add]
    exact Shape.ring.add_mem
      (Shape.ring.add_mem (intrinsic (i:=0) (j:=2)) (intrinsic (i:=0) (j:=3)))
      (Shape.ring.add_mem (intrinsic (i:=1) (j:=2)) (intrinsic (i:=1) (j:=3)))

lemma Ordinary.add {x y : V Phase} (a : Ordinary x) (b : Ordinary y) : Ordinary (x+y) :=
  fun _ => cartIn.range.add_mem (a _) (b _)

lemma positions (e) : Ordinary (edgeP e) := by
  cases e
  · exact xcol
  · exact ycol
  rw [zcol];exact xcol.add ycol

lemma velocities (e) : Ordinary (edgeV e) := by
  cases e
  · exact ucol
  · exact wcol
  exact ucol.add wcol

lemma side_ordinary : Ordinary side := fun e => (positions e).dot (positions e)
lemma rate_ordinary : Ordinary rate := fun e => (positions e).dot (velocities e)

#print axioms time
end
end Three.RealPhase.Data.Radial
