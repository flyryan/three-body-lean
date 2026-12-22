module

public import SideLaw.Equations

/-! # The measured derivatives in Newtonian motion -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Signal

open ThreeBody.Release
variable {M : Masses} {f : ℝ → Triple3} {t e : ℝ}

lemma by_body {w : Triple3} (h : HasDerivAt f w t) :
    HasDerivAt (fun u => (f u).1) w.1 t ∧
    HasDerivAt (fun u => (f u).2.1) w.2.1 t ∧
    HasDerivAt (fun u => (f u).2.2) w.2.2 t := by
  have hh := (ContinuousLinearMap.snd ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h
  exact ⟨(ContinuousLinearMap.fst ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hh,
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hh⟩

lemma regular_near (h : Physical M e f t) (ho : Sundman.ordinary (f t)) :
    ∀ᶠ u in 𝓝 t, Sundman.ordinary (f u) :=
  Sundman.ordinary_near h.cont ho

end ThreeBody.Space.Signal

namespace ThreeBody.Space.Sides

open ThreeBody.Release

def distances (P : Triple3) := (‖P.2.1-P.1‖,‖P.2.2-P.2.1‖,‖P.1-P.2.2‖)

structure Edge where
  q : ℝ → E
  u : ℝ → E

def Edge.row (x : Edge) : Row :=
  ⟨fun t => ‖x.q t‖^2,fun t => ⟪x.q t,x.u t⟫,fun t => ‖x.u t‖^2⟩

def Edge.skew (x y : Edge) (t : ℝ) :=
  ⟪x.q t,y.u t⟫ - ⟪x.u t,y.q t⟫

structure Cycle (x y z : Edge) : Prop where
  sides : ∀ t, z.q t = -(x.q t+y.q t)
  speeds : ∀ t, z.u t = -(x.u t+y.u t)

variable {X Y Z : Edge}

lemma Cycle.rotate (h : Cycle X Y Z) : Cycle Y Z X := by
  constructor
  · intro t
    rw [h.sides]
    abel
  intro t
  rw [h.speeds]
  abel

lemma Cycle.skew (h : Cycle X Y Z) : X.skew Y = Y.skew Z := by
  funext t
  simp only [Edge.skew,h.sides,h.speeds,inner_neg_right,inner_add_right]
  rw [real_inner_comm (Y.q t) (X.u t),real_inner_comm (Y.u t) (X.q t),
    real_inner_comm (Y.q t) (Y.u t)]
  ring

lemma Cycle.inner (h : Cycle X Y Z) (t : ℝ) :
    mid X.row Y.row Z.row t = ⟪X.q t,Y.q t⟫ := by
  simp only [mid,Edge.row,h.sides,norm_neg,norm_add_sq_real]
  ring

lemma Cycle.speed (h : Cycle X Y Z) (t : ℝ) :
    changeMid X.row Y.row Z.row t - X.skew Y t = 2*⟪X.u t,Y.q t⟫ := by
  simp only [changeMid,Edge.row,Edge.skew,h.sides,h.speeds,inner_neg_right,
    inner_neg_left,inner_add_right,inner_add_left]
  rw [real_inner_comm (Y.q t) (X.u t)]
  ring

variable {t T i j k : ℝ}

def vec (T i : ℝ) (X Y Z : Edge) (t : ℝ) :=
  along T i X.row Z.row t • X.q t + across i Y.row Z.row t • Y.q t

lemma Cycle.force_proj (h : Cycle X Y Z) (T i t : ℝ) :
    ⟪X.q t,vec T i X Y Z t⟫ = force T i X.row Y.row Z.row t := by
  rw [vec,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,force,h.inner]
  rfl

lemma Cycle.work_proj (h : Cycle X Y Z) (T i t : ℝ) :
    2*⟪X.u t,vec T i X Y Z t⟫ =
      work T i X.row Y.row Z.row t - across i Y.row Z.row t*X.skew Y t := by
  rw [vec,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm (X.q t) (X.u t),work]
  rw [sub_eq_iff_eq_add.mp (h.speed t)]
  change 2*(_+_) = 2*_ *⟪X.q t,X.u t⟫ + _ - _
  ring

lemma Cycle.twist_proj (h : Cycle X Y Z) (T i j t : ℝ) :
    ⟪X.q t,vec T j Y Z X t⟫ - ⟪vec T i X Y Z t,Y.q t⟫ =
      twist T i j X.row Y.row Z.row t := by
  simp only [vec,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,twist,h.inner,h.rotate.rotate.inner]
  rw [real_inner_comm (X.q t) (Z.q t)]
  change _ - (_ + _ * ‖Y.q t‖^2) = _ + _ - _ * ‖Y.q t‖^2
  ring

structure Moves (T i : ℝ) (X Y Z : Edge) : Prop where
  mass : 0 < i
  nonzero : X.q 0 ≠ 0
  speed : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt X.q (X.u t) t
  accel : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt X.u (vec T i X Y Z t) t

lemma Moves.project (h : Moves T i X Y Z) (g : Cycle X Y Z) :
    Law T i (X.skew Y) X.row Y.row Z.row := by
  refine ⟨h.mass,pow_pos (norm_pos_iff.mpr h.nonzero) _,?_,?_,?_⟩
  · exact h.speed.mono (fun _ ht => ht.norm_sq)
  · filter_upwards [h.speed,h.accel] with t hu hv
    have hd := hu.inner ℝ hv
    rw [g.force_proj,real_inner_self_eq_norm_sq,add_comm] at hd
    exact hd
  filter_upwards [h.accel] with t ht
  have hd := ht.norm_sq
  rw [g.work_proj] at hd
  exact hd

lemma spin_rate (g : Cycle X Y Z) (hx : Moves T i X Y Z) (hy : Moves T j Y Z X) :
    Rate (X.skew Y) (twist T i j X.row Y.row Z.row) := by
  filter_upwards [hx.speed,hx.accel,hy.speed,hy.accel] with t ha hb hc hd
  have hw := (ha.inner ℝ hd).sub (hb.inner ℝ hc)
  rw [add_comm _ ⟪X.u t,Y.u t⟫,add_sub_add_left_eq_sub] at hw
  rw [g.twist_proj] at hw
  exact hw

def record (X Y Z : Edge) : Shape := ⟨X.row,Y.row,Z.row,X.skew Y⟩

theorem projection (g : Cycle X Y Z) (hx : Moves T i X Y Z)
    (hy : Moves T j Y Z X) (hz : Moves T k Z X Y) : Dynamics T i j k (record X Y Z) := by
  have hy' := hy.project g.rotate
  have hz' := hz.project g.rotate.rotate
  rw [←g.skew] at hy'
  rw [←g.rotate.skew,←g.skew] at hz'
  exact ⟨hx.project g,hy',hz',spin_rate g hx hy⟩

end ThreeBody.Space.Sides

namespace ThreeBody.Space.Sides

open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
variable {F : Set ℝ} {Q W : Triple3} {n : ℕ}

lemma Cycle.vec_formula (h : Cycle X Y Z) (T i t : ℝ) :
    vec T i X Y Z t = (-(T-i)) • pull (X.q t) +
      i • (pull (Y.q t)+pull (Z.q t)) := by
  simp only [vec,along,across,factor,Edge.row,Real.sqrt_sq (norm_nonneg _),pull,
    inv_pow,h.sides]
  module

def a (q : Triple3) := q.2.1-q.1

def b (q : Triple3) := q.2.2-q.2.1

def c (q : Triple3) := q.1-q.2.2

lemma reverse (x y : E) : pull (x-y) = -pull (y-x) := by
  unfold pull
  rw [norm_sub_rev x y,←smul_neg,neg_sub]

def total (M : Masses) := M.G*M.total

def oppositeA (M : Masses) := M.G*M.m₃

def oppositeB (M : Masses) := M.G*M.m₁

def oppositeC (M : Masses) := M.G*M.m₂

lemma accelA (M : Masses) (P : Triple3) :
    a (M.accel P) = (-(total M-oppositeA M)) • pull (a P) +
      oppositeA M • (pull (b P)+pull (c P)) := by
  unfold a b c Masses.accel total oppositeA Masses.total
  dsimp only
  rw [reverse P.1 P.2.2]
  module

lemma accelB (M : Masses) (P : Triple3) :
    b (M.accel P) = (-(total M-oppositeB M)) • pull (b P) +
      oppositeB M • (pull (c P)+pull (a P)) := by
  unfold a b c Masses.accel total oppositeB Masses.total
  dsimp only
  rw [reverse P.1 P.2.2]
  module

lemma accelC (M : Masses) (P : Triple3) :
    c (M.accel P) = (-(total M-oppositeC M)) • pull (c P) +
      oppositeC M • (pull (a P)+pull (b P)) := by
  unfold a b c Masses.accel total oppositeC Masses.total
  dsimp only
  rw [reverse P.1 P.2.2]
  module

def edge (u : Triple3 → E) (f : ℝ → Triple3) : Edge :=
  ⟨fun t => u (f t),fun t => u (deriv f t)⟩

def observed (f : ℝ → Triple3) :=
  record (edge a f) (edge b f) (edge c f)

lemma triangle (f : ℝ → Triple3) : Cycle (edge a f) (edge b f) (edge c f) := by
  constructor <;> intro t <;> simp only [edge,a,b,c] <;> abel

def LinearEdge (u : Triple3 → E) :=
  ∀ ⦃g : ℝ → Triple3⦄ ⦃V : Triple3⦄ ⦃t : ℝ⦄, HasDerivAt g V t →
    HasDerivAt (fun y => u (g y)) (u V) t

lemma linearA : LinearEdge a := by
  intro g w t ht
  obtain ⟨ha,hb,_⟩ := Signal.by_body ht
  exact hb.sub ha

lemma linearB : LinearEdge b := by
  intro g w t ht
  obtain ⟨_,hb,hc⟩ := Signal.by_body ht
  exact hc.sub hb

lemma linearC : LinearEdge c := by
  intro g w t ht
  obtain ⟨ha,_,hc⟩ := Signal.by_body ht
  exact ha.sub hc

lemma vector_motion (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P)
    {u v w : Triple3 → E} (h : Cycle (edge u f) (edge v f) (edge w f))
    (hl : LinearEdge u) (hu : u P ≠ 0) (hi : 0 < i)
    (he : ∀ Q, u (M.accel Q) = (-(total M-i)) • pull (u Q) + i • (pull (v Q)+pull (w Q))) :
    Moves (total M) i (edge u f) (edge v f) (edge w f) := by
  have hh := H.flight
  have hs := Signal.regular_near (hh.laws _ hh.origin) (by rw [H.position];exact ho)
  refine ⟨hi,by simpa only [edge,H.position] using hu,?_,?_⟩
  · filter_upwards [hs,hh.isOpen.mem_nhds hh.origin] with t ht hm
    exact hl ((hh.laws _ hm).regular ht).2.1.hasDerivAt
  filter_upwards [hs,hh.isOpen.mem_nhds hh.origin] with t ht hm
  have hw := hl ((hh.laws _ hm).regular ht).2.2
  rw [he] at hw
  rw [h.vec_formula]
  exact hw

theorem dynamics (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P) :
    Dynamics (total M) (oppositeA M) (oppositeB M) (oppositeC M) (observed f) := by
  obtain ⟨ha,hb,hc⟩ := (ordinary_edges _).mp ho
  have ht := triangle f
  exact projection ht
    (vector_motion H ho ht linearA ha (mul_pos M.grav M.h₃) (accelA M))
    (vector_motion H ho ht.rotate linearB hb (mul_pos M.grav M.h₁) (accelB M))
    (vector_motion H ho ht.rotate.rotate linearC hc (mul_pos M.grav M.h₂) (accelC M))

end ThreeBody.Space.Sides
