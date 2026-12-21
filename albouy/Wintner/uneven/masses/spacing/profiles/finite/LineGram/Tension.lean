module

public import LineGram.Planes

@[expose] public section
namespace LineGram
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts Finset
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


def spread (F : Frame) (m : Col) := G m (left F m) (left F m)
def tension (F : Frame) (m : Col) := -G m (left F m) (right F m)
def inertia (F : Frame) (m : Col) := G m (right F m) (right F m)

variable {F : Frame} {m : Col}
local notation "u" => share F m
local notation "Y" => left F m
local notation "Z" => right F m
local notation "A" => F.params m
local notation "P" => spread F m
local notation "T" => tension F m
local notation "R" => inertia F m


lemma left_varies (F : Frame) (m : Col) : Varies (left F m) := by
  apply varies F.y0
  simp [left]

lemma spread_pos (h : Chart F m) : 0<P :=
  positive h.pos (left_varies F m)

lemma negative_cross (F : Frame) (m : Col) :
    G m (left F m) (right F m)= -tension F m := (neg_neg _).symm

lemma tension_pos (h : Chart F m) (s : StrictMono F.X) : 0<T := by
  have n:=negative h.pos s (left_varies F m)
  rw [left_force h] at n
  exact neg_pos.mpr n

lemma stiffness (h : Chart F m) : R=(A).k*T-(A).n*P := by
  have v:=mirror m F.X Z Y
  rw [left_force h,right_force h,plusR,scaleR,scaleR] at v
  unfold inertia tension spread
  linear_combination v

lemma nonsingular (h : Chart F m) (s : StrictMono F.X) : (A).n≠0 := by
  intro e
  have a:=negative h.pos s (transverse_varies F m (A).k)
  rw [map_add,map_smul,left_force h,right_force h,e,neg_zero,zero_smul,zero_add,
    neg_smul,neg_add_cancel,zeroR] at a
  exact lt_irrefl 0 a

lemma damping (h : Chart F m) (s : StrictMono F.X) : 0<(A).k := by
  let w:=T/P
  let V:=Z+w • Y
  have vw : Varies V := transverse_varies F m w
  have a : 0<w:=div_pos (tension_pos h s) (spread_pos h)
  have b : G m V Y=0 := by
    rw [show V=Z+w • Y from rfl,plus,scale,sym m Z,negative_cross]
    change -T + T/P*P=0
    rw [div_mul_cancel₀ _ (spread_pos h).ne',neg_add_cancel]
  have c : 0<G m V Z := by
    have d:=positive h.pos vw
    have t : G m V V=G m V Z+w*G m V Y := (plusR m V Z (w • Y)).trans
      (by rw [scaleR])
    rwa [t,b,mul_zero,add_zero] at d
  have v:=negative h.pos s vw
  have e : gravity m F.X V= (-(A).n) • Y + (-(A).k) • Z + w • Z := by
    rw [show V=Z+w • Y from rfl,map_add,map_smul,right_force h,left_force h]
  rw [e,plusR,plusR,scaleR,scaleR,scaleR,b] at v
  by_contra! bad
  have o:=mul_nonneg (neg_nonneg.mpr bad) c.le
  have z:=mul_pos a c
  linarith only [v,o,z]

lemma allowed (h : Chart F m) (s : StrictMono F.X) : LinePairs.checkK (A).k≠0 := by
  have r:=damping h s
  apply ne_of_gt
  unfold LinePairs.checkK
  positivity

end

end LineGram
