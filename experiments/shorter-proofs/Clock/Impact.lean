module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The two-thirds law in physical time

The original positions determine the rate H and the relative energy h. Work
with the limits of H²/r and H³/(t−a) as the physical time t tends to an
encounter at a. Both are scalar quotients with nonzero limiting coefficients.
No change of independent variable enters the proof.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace Clock

abbrev Trace := ℝ → ℝ

def Rate (t : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ᶠ s in 𝓝 t, HasDerivAt f (g s) s

end Clock
end
end

/-! # Newtonian motions and their maximal intervals -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody

structure Masses where
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  G : ℝ
  h₁ : 0 < m₁
  h₂ : 0 < m₂
  h₃ : 0 < m₃
  grav : 0 < G

abbrev Bodies.{u_2} (E : Type u_2) := E × E × E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def leftGap (Q : Bodies E) := Q.2.1 - Q.1

def rightGap (Q : Bodies E) := Q.2.2 - Q.2.1

omit [InnerProductSpace ℝ E] in
lemma gap_sum (Q : Bodies E) : leftGap Q + rightGap Q = Q.2.2 - Q.1 := by
  unfold leftGap rightGap
  abel

namespace Gaps

def regular (u w : E) : Prop := 0 < ‖u‖ ∧ 0 < ‖w‖ ∧ 0 < ‖u+w‖

end Gaps

def pull (u : E) := (‖u‖^3)⁻¹ • u

namespace Masses

variable (M : Masses)

def total := M.m₁ + M.m₂ + M.m₃

lemma total_pos : 0 < M.total := add_pos (add_pos M.h₁ M.h₂) M.h₃

def center (Q : Bodies E) :=
  M.total⁻¹ • (M.m₁ • Q.1 + M.m₂ • Q.2.1 + M.m₃ • Q.2.2)

/-- Newtonian acceleration of each labeled body. In the applications below
the three pair distances are positive everywhere on the open time interval. -/
def accel (Q : Bodies E) : Bodies E :=
  (M.G • (M.m₂ • pull (Q.2.1-Q.1) + M.m₃ • pull (Q.2.2-Q.1)),
   M.G • (M.m₃ • pull (Q.2.2-Q.2.1) - M.m₁ • pull (Q.2.1-Q.1)),
   M.G • (-(M.m₁ • pull (Q.2.2-Q.1)) - M.m₂ • pull (Q.2.2-Q.2.1)))

/-- Centered mass inner product expressed in pair differences. -/
def relative (Q V : Bodies E) :=
  M.m₁*M.m₂/M.total * ⟪Q.2.1-Q.1,V.2.1-V.1⟫ +
  M.m₂*M.m₃/M.total * ⟪Q.2.2-Q.2.1,V.2.2-V.2.1⟫ +
  M.m₁*M.m₃/M.total * ⟪Q.2.2-Q.1,V.2.2-V.1⟫

def spread (Q : Bodies E) := M.relative Q Q

def binding (Q : Bodies E) :=
  M.G*M.m₁*M.m₂/‖Q.2.1-Q.1‖ + M.G*M.m₂*M.m₃/‖Q.2.2-Q.2.1‖ +
    M.G*M.m₁*M.m₃/‖Q.2.2-Q.1‖

def energyOf (Q V : Bodies E) := M.spread V/2 - M.binding Q

end Masses

def components (Q : Bodies E) (u : E) : Bodies ℝ :=
  (⟪Q.1,u⟫,⟪Q.2.1,u⟫,⟪Q.2.2,u⟫)

def Masses.angular (M : Masses) (Q V : Bodies E) (u z : E) :=
  M.relative (components Q u) (components V z) -
  M.relative (components V u) (components Q z)

namespace Sundman

variable {t : ℝ} {q : ℝ → Bodies E}

def ordinary (Q : Bodies E) := Gaps.regular (leftGap Q) (rightGap Q)

omit [InnerProductSpace ℝ E] in
lemma ordinary_near (hq : ContinuousAt q t) (ht : ordinary (q t)) :
    ∀ᶠ s in 𝓝 t, ordinary (q s) := by
  have a := hq.snd.fst.sub hq.fst
  have b := hq.snd.snd.sub hq.snd.fst
  filter_upwards [a.norm.eventually (lt_mem_nhds ht.1),b.norm.eventually (lt_mem_nhds ht.2.1),
    (a.add b).norm.eventually (lt_mem_nhds ht.2.2)] with s ha hb hc
  exact ⟨ha,hb,hc⟩

end Sundman

end ThreeBody

namespace ThreeBody.Space

abbrev E := EuclideanSpace ℝ (Fin 3)

abbrev Triple3 := Bodies E

def diag (x : E) : Triple3 := (x,x,x)

/-! ## Physical time, including binary collisions -/

def unitEdge (x : E) := ‖x‖⁻¹ • x

/-- No impulse on the remaining body. The directed separation has one unit
limit from both sides. Normalizing the zero vector returns the zero vector. -/
def Crossing (edge third : ℝ → E) (t : ℝ) : Prop :=
  DifferentiableAt ℝ third t ∧
    ∃ d, ‖d‖ = 1 ∧ Tendsto (fun s => unitEdge (edge s)) (𝓝[≠] t) (𝓝 d)

/-- Local laws for a position curve, with internal energy e. At a binary
collision require differentiability of the center and the outside body,
and a common limiting direction. No lift, time change, speed at contact,
or assumption of an isolated collision occurs here. -/
structure Physical (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) : Prop where
  apart : 0 < M.spread (f t)
  cont : ContinuousAt f t
  center : DifferentiableAt ℝ (fun s => M.center (f s)) t
  regular : Sundman.ordinary (f t) →
    M.energyOf (f t) (deriv f t) = e ∧
    DifferentiableAt ℝ f t ∧ HasDerivAt (deriv f) (M.accel (f t)) t
  first : (f t).1 = (f t).2.1 →
    Crossing (fun s => (f s).2.1 - (f s).1) (fun s => (f s).2.2) t
  second : (f t).2.1 = (f t).2.2 →
    Crossing (fun s => (f s).2.2 - (f s).2.1) (fun s => (f s).1) t
  last : (f t).2.2 = (f t).1 →
    Crossing (fun s => (f s).1 - (f s).2.2) (fun s => (f s).2.1) t

structure Flight (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  isOpen : IsOpen D
  interval : IsPreconnected D
  origin : 0 ∈ D
  laws : ∀ t ∈ D, Physical M e f t

lemma ordinary_edges (q : Triple3) : Sundman.ordinary q ↔
    q.2.1 - q.1 ≠ 0 ∧ q.2.2 - q.2.1 ≠ 0 ∧ q.1 - q.2.2 ≠ 0 := by
  have he : leftGap q + rightGap q = -(q.1-q.2.2) := by unfold leftGap rightGap; abel
  rw [Sundman.ordinary,Gaps.regular,he,norm_neg]
  simp only [norm_pos_iff,leftGap,rightGap]

def Arrival (f : ℝ → Triple3) (D : Set ℝ) (x y : E) : Prop :=
  (BddAbove D → Tendsto f (𝓝[<] (sSup D)) (𝓝 (diag (x + sSup D • y)))) ∧
  (BddBelow D → Tendsto f (𝓝[>] (sInf D)) (𝓝 (diag (x + sInf D • y))))

def LocallyFinite (f : ℝ → Triple3) (D : Set ℝ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, {t ∈ Icc a b | ¬ Sundman.ordinary (f t)}.Finite

/-- A solution in physical time for all three bodies, including the
positions at binary collisions. The values of f outside D do not matter. -/
structure MaximalFlight (M : Masses) (Q V : Triple3) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  flight : Flight M (M.energyOf Q V) D f
  position : f 0 = Q
  velocity : HasDerivAt f V 0
  finite : LocallyFinite f D
  ends : Arrival f D (M.center Q) (M.center V)
  all : ∀ x y : E, M.angular Q V x y ≠ 0 → D = univ
  longest : ∀ e D' g, Flight M e D' g → g 0 = Q → HasDerivAt g V 0 →
    D' ⊆ D ∧ EqOn f g D'

namespace Flight

variable {M : Masses} {t e : ℝ} {D : Set ℝ} {f : ℝ → Triple3} (A : Flight M e D f)
include A

lemma near (ht : t ∈ D) : ∀ᶠ s in 𝓝 t, Physical M e f s :=
  eventually_of_mem (A.isOpen.mem_nhds ht) A.laws

end Flight

end ThreeBody.Space

end
end

/-! ## Continuity of the spectator velocity -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Clock

/-- The acceleration is bounded only off the observation. -/
lemma velocity {a : ℝ} {x v q : Trace}
    (hx : Rate a x v) (hv : ∀ᶠ y in 𝓝[≠] a, HasDerivAt v (q y) y)
    (hc : ContinuousAt q a) : ContinuousAt v a := by
  let C := ‖q a‖ + 1
  have pc : 0 ≤ C := add_nonneg (norm_nonneg _) zero_le_one
  have hb : ∀ᶠ y in 𝓝 a, ‖q y‖ < C := hc.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨l,r,ha,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hx.and (hb.and (eventually_nhdsWithin_iff.mp hv)))
  have mvt {i j} (hi : i ∈ Ioo l r) (hj : j ∈ Ioo l r) (hij : i < j) :
      ∃ u ∈ Ioo i j, v u = slope x i j := by
    have hs : Icc i j ⊆ Ioo l r :=
      fun _ ht => ⟨hi.1.trans_le ht.1,ht.2.trans_lt hj.2⟩
    rw [slope_def_field]
    exact exists_hasDerivAt_eq_slope x v hij
      (fun _ ht => (h (hs ht)).1.continuousAt.continuousWithinAt)
      (fun _ ht => (h (hs (Ioo_subset_Icc_self ht))).1)
  have diff {i j} (hi : i ∈ Ioo l r) (hj : j ∈ Ioo l r) (hij : i ≤ j)
      (side : j < a ∨ a < i) : ‖v j-v i‖ ≤ C * ‖j-i‖ := by
    have hs : Icc i j ⊆ Ioo l r :=
      fun _ ht => ⟨hi.1.trans_le ht.1,ht.2.trans_lt hj.2⟩
    refine (convex_Icc i j).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := q) ?_
      (fun _ ht => (h (hs ht)).2.1.le) (left_mem_Icc.mpr hij) (right_mem_Icc.mpr hij)
    intro t ht
    have hn : t ≠ a := by rcases side with h|h <;> have := ht.1 <;> have := ht.2 <;> linarith
    exact ((h (hs ht)).2.2 hn).hasDerivWithinAt
  have bound : ∀ᶠ t in 𝓝[≠] a, ‖v t - slope x a t‖ ≤ C * ‖t-a‖ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ha),
      eventually_mem_nhdsWithin] with t ht hn
    rcases lt_or_gt_of_ne (show t ≠ a from hn) with lt|lt
    · obtain ⟨u,hu,he⟩ := mvt ht ha lt
      rw [slope_comm,←he,norm_sub_rev,norm_sub_rev t]
      refine (diff ht ⟨ht.1.trans hu.1,hu.2.trans ha.2⟩ hu.1.le (.inl hu.2)).trans ?_
      apply mul_le_mul_of_nonneg_left _ pc
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hu.1),abs_of_pos (sub_pos.mpr lt)]
      linarith [hu.2]
    obtain ⟨u,hu,he⟩ := mvt ha ht lt
    rw [←he]
    refine (diff ⟨ha.1.trans hu.1,hu.2.trans ht.2⟩ ht hu.2.le (.inr hu.1)).trans ?_
    apply mul_le_mul_of_nonneg_left _ pc
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hu.2),abs_of_pos (sub_pos.mpr lt)]
    linarith [hu.1]
  have hh : Tendsto (fun t => C * ‖t-a‖) (𝓝[≠] a) (𝓝 0) := by
    have e : Tendsto (fun t : ℝ => t-a) (𝓝[≠] a) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a)).sub_const a)
    simpa using e.norm.const_mul C
  have hz : Tendsto (fun t => v t - slope x a t) (𝓝[≠] a) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) bound hh)
  rw [continuousAt_iff_punctured_nhds]
  simpa using hz.add (hasDerivAt_iff_tendsto_slope.mp hx.self_of_nhds)

end Clock
end
end

/-! ## One isolated pair

A is the spectator. Use X = C − B and Y = A − (b B + c C)/(b+c).
At a contact of B and C, only the limiting direction D of X is needed.
There is no change of spatial or time units. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Binary
open Clock

abbrev Vector := ℝ → E

structure Path where
  M : Masses
  e : ℝ
  X : Vector
  Y : Vector
  D : E

namespace Path
variable (P : Path)

def pair := P.M.m₂ + P.M.m₃
def b := P.M.m₂/P.pair
def c := P.M.m₃/P.pair
def μ := P.M.m₂*P.M.m₃/P.pair
def ν := P.M.m₁*P.pair/P.M.total
def k := P.M.G*P.pair

lemma pair_pos : 0 < P.pair := add_pos P.M.h₂ P.M.h₃
lemma μ_pos : 0 < P.μ := div_pos (mul_pos P.M.h₂ P.M.h₃) P.pair_pos
lemma k_pos : 0 < P.k := mul_pos P.M.grav P.pair_pos

def R (t : ℝ) := P.Y t + P.c • P.X t
def S (t : ℝ) := P.Y t - P.b • P.X t
def r (t : ℝ) := ‖P.X t‖
def u (t : ℝ) := ‖P.R t‖⁻¹
def z (t : ℝ) := ‖P.S t‖⁻¹

def v := deriv P.X
def w := deriv P.Y
def F (t : ℝ) := (P.M.G*P.M.m₁) • (P.z t^3 • P.S t - P.u t^3 • P.R t)
def Q (t : ℝ) := (-P.M.G*P.M.total) •
  ((P.b*P.u t^3) • P.R t + (P.c*P.z t^3) • P.S t)
def U (t : ℝ) := P.M.G*P.M.m₁*(P.M.m₂*P.u t+P.M.m₃*P.z t)
def h (t : ℝ) := (P.e+P.U t-P.ν*‖P.w t‖^2/2)/P.μ

def H (t : ℝ) := ⟪P.X t,P.v t⟫
def p (t : ℝ) := P.r t • P.v t
def axis (t : ℝ) := if P.X t = 0 then P.D else unitEdge (P.X t)
structure Ordinary (t : ℝ) : Prop where
  first : P.X t ≠ 0
  second : P.R t ≠ 0
  third : P.S t ≠ 0
  x : HasDerivAt P.X (P.v t) t
  y : HasDerivAt P.Y (P.w t) t
  inner : HasDerivAt P.v ((-P.k*(P.r t)⁻¹^3) • P.X t + P.F t) t
  outer : HasDerivAt P.w (P.Q t) t
  energy : ‖P.v t‖^2 = 2*P.h t + 2*P.k*(P.r t)⁻¹

structure Through (a : ℝ) : Prop where
  x : ContinuousAt P.X a
  y : DifferentiableAt ℝ P.Y a
  second : P.R a ≠ 0
  third : P.S a ≠ 0
  regular : P.X a ≠ 0 → P.Ordinary a
  near : ∀ᶠ t in 𝓝[≠] a, P.Ordinary t
  face : P.X a = 0 → Tendsto (fun t => unitEdge (P.X t)) (𝓝[≠] a) (𝓝 P.D)

variable {P} {a t : ℝ}

lemma Ordinary.pos (o : P.Ordinary t) : 0 < P.r t := norm_pos_iff.mpr o.first

lemma Through.y_rate (h : P.Through a) : ∀ᶠ t in 𝓝 a, HasDerivAt P.Y (P.w t) t := by
  filter_upwards [eventually_nhdsWithin_iff.mp h.near] with t ht
  rcases eq_or_ne t a with rfl|e
  · exact h.y.hasDerivAt
  exact (ht e).y

lemma Through.data (h : P.Through a) :
    ContinuousAt P.R a ∧ ContinuousAt P.S a ∧
      ContinuousAt P.u a ∧ ContinuousAt P.z a := by
  have hr : ContinuousAt P.R a := h.y.continuousAt.add (h.x.const_smul P.c)
  have hs : ContinuousAt P.S a := h.y.continuousAt.sub (h.x.const_smul P.b)
  exact ⟨hr,hs,hr.norm.inv₀ (norm_ne_zero_iff.mpr h.second),
    hs.norm.inv₀ (norm_ne_zero_iff.mpr h.third)⟩

lemma Through.Q (h : P.Through a) : ContinuousAt P.Q a := by
  obtain ⟨hr,hs,hu,hz⟩ := h.data
  exact (((continuousAt_const.mul (hu.pow 3)).smul hr).add
    ((continuousAt_const.mul (hz.pow 3)).smul hs)).const_smul (-P.M.G*P.M.total)

lemma Through.F (h : P.Through a) : ContinuousAt P.F a := by
  obtain ⟨hr,hs,hu,hz⟩ := h.data
  exact (((hz.pow 3).smul hs).sub ((hu.pow 3).smul hr)).const_smul (P.M.G*P.M.m₁)

lemma Through.w (h : P.Through a) : ContinuousAt P.w a := by
  have coord (i : Fin 3) : ContinuousAt (fun s => P.w s i) a := by
    let π := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i
    refine Clock.velocity (x := fun s => P.Y s i) (q := fun s => P.Q s i) ?_ ?_
      (π.continuous.continuousAt.comp h.Q)
    · exact h.y_rate.mono fun s hs => π.hasFDerivAt.comp_hasDerivAt s hs
    exact h.near.mono fun s hs => π.hasFDerivAt.comp_hasDerivAt s hs.outer
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp (continuousAt_pi.mpr coord)

lemma Through.U (h : P.Through a) : ContinuousAt P.U a :=
  continuousAt_const.mul ((continuousAt_const.mul h.data.2.2.1).add
    (continuousAt_const.mul h.data.2.2.2))

lemma Through.energy (h : P.Through a) : ContinuousAt P.h a :=
  ((continuousAt_const.add h.U).sub
    ((continuousAt_const.mul (h.w.norm.pow 2)).div_const _)).div_const _

end Path
end ThreeBody.Space.Binary
end
end

/-! ## Radial and vector equations -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Binary.Path
open Clock
variable {P : Path} {t a : ℝ}

lemma length_rate {X : Vector} {v : E} (hx : HasDerivAt X v t) (hn : X t ≠ 0) :
    HasDerivAt (fun s => ‖X s‖) (‖X t‖⁻¹ * ⟪X t,v⟫) t := by
  have hr := norm_pos_iff.mpr hn
  have h := hx.norm_sq.sqrt (sq_pos_of_pos hr).ne'
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert! h using 1
  field_simp

lemma Ordinary.axis (o : P.Ordinary t) : P.axis t = (P.r t)⁻¹ • P.X t :=
  ite_eq_right o.first

lemma Ordinary.radial (o : P.Ordinary t) :
    HasDerivAt P.r ((P.r t)⁻¹*P.H t) t :=
  length_rate o.x o.first

lemma Ordinary.r_energy (o : P.Ordinary t) :
    P.r t * ‖P.v t‖^2 = 2*(P.k + P.r t*P.h t) := by
  rw [o.energy]
  have h := o.pos
  field_simp
  ring

lemma Ordinary.run (o : P.Ordinary t) :
    HasDerivAt P.H (‖P.v t‖^2 - P.k*(P.r t)⁻¹ + ⟪P.X t,P.F t⟫) t := by
  have hd := o.x.inner ℝ o.inner
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hd
  have hr := o.pos
  have he : -P.k*(P.r t)⁻¹^3*‖P.X t‖^2 = -P.k*(P.r t)⁻¹ := by
    change -P.k*(P.r t)⁻¹^3*P.r t^2 = _
    field_simp
  rw [he] at hd
  convert! hd using 1
  ring

lemma Ordinary.H_rate (o : P.Ordinary t) :
    HasDerivAt P.H (2*P.h t+P.k*(P.r t)⁻¹+⟪P.X t,P.F t⟫) t := by
  convert! o.run using 1
  rw [o.energy]
  ring

end ThreeBody.Space.Binary.Path
end
end

/-! ## The matching limits -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Binary.Path
open Clock
variable {P : Path} {t a : ℝ}

lemma Through.r (h : P.Through a) : ContinuousAt P.r a := h.x.norm

lemma Through.p (h : P.Through a) : ContinuousAt P.p a := by
  by_cases hx : P.X a = 0
  · have hz : P.r a = 0 := by simp [Path.r,hx]
    rw [continuousAt_iff_punctured_nhds,show P.p a = 0 by simp [Path.p,hz]]
    have hh : ContinuousAt (fun t => P.r t * (2*(P.k + P.r t*P.h t))) a :=
      h.r.mul (continuousAt_const.mul (continuousAt_const.add (h.r.mul h.energy)))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have q := hh.sqrt.continuousWithinAt (s := {a}ᶜ) |>.tendsto
    simp only [hz,zero_mul,Real.sqrt_zero] at q
    apply q.congr'
    filter_upwards [h.near] with t ht
    rw [← ht.r_energy,Path.p,norm_smul,Real.norm_eq_abs,abs_of_pos ht.pos]
    rw [show P.r t * (P.r t * ‖P.v t‖^2) = (P.r t * ‖P.v t‖)^2 by ring,
      Real.sqrt_sq (mul_nonneg ht.pos.le (norm_nonneg _))]
  have hv : ContinuousAt P.v a := (h.regular hx).inner.continuousAt
  exact h.r.smul hv

lemma Through.axis (h : P.Through a) : ContinuousAt P.axis a := by
  by_cases hx : P.X a = 0
  · rw [continuousAt_iff_punctured_nhds,show P.axis a = P.D from ite_eq_left hx]
    exact (h.face hx).congr' (h.near.mono fun _ o => o.axis.symm)
  exact ((h.r.inv₀ (norm_ne_zero_iff.mpr hx)).smul h.x).congr
    ((h.x.eventually_ne hx).mono fun _ hn => (show P.axis _ = _ from ite_eq_right hn).symm)

lemma Through.H (h : P.Through a) : ContinuousAt P.H a := by
  have e : P.H = fun s => ⟪P.axis s,P.p s⟫ := by
    ext s
    by_cases hs : P.X s = 0
    · simp [Path.H,Path.p,Path.r,hs]
    rw [Path.axis,ite_eq_right hs,unitEdge,Path.p,real_inner_smul_left,real_inner_smul_right]
    exact (inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hs) _).symm
  rw [e]
  exact h.axis.inner h.p

/-- Multiplying H' by the separation removes the singularity. -/
def B (P : Path) (t : ℝ) := P.k + P.r t * (2*P.h t + ⟪P.X t,P.F t⟫)

lemma Ordinary.radial_force (o : P.Ordinary t) : HasDerivAt P.H (P.B t / P.r t) t := by
  have hp := o.pos
  convert! o.H_rate using 1
  unfold B
  field_simp
  ring

lemma Through.B (h : P.Through a) : ContinuousAt P.B a :=
  continuousAt_const.add (h.r.mul ((continuousAt_const.mul h.energy).add (h.x.inner h.F)))

lemma Through.B_limit (h : P.Through a) (hx : P.X a = 0) :
    Tendsto P.B (𝓝[≠] a) (𝓝 P.k) := by
  simpa only [show P.B a = P.k by simp [Path.B,Path.r,hx]] using
    (h.B.continuousWithinAt (s := {a}ᶜ)).tendsto

lemma Through.stretch (h : P.Through a) (hx : P.X a = 0) :
    ∀ᶠ t in 𝓝[≠] a, P.H t ≠ 0 := by
  have hd : ∀ᶠ t in 𝓝[≠] a, HasDerivAt P.H (P.B t / P.r t) t :=
    h.near.mono fun _ o => o.radial_force
  have hr : Tendsto P.r (𝓝[≠] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,h.near.mono fun _ o => o.pos⟩
    simpa only [show P.r a = 0 by simp [Path.r,hx]] using
      (h.r.continuousWithinAt (s := {a}ᶜ)).tendsto
  have u : Tendsto (fun t => P.H t / (t-a)) (𝓝[≠] a) atTop := by
    refine HasDerivAt.lhopital_zero_nhdsNE hd
      (Eventually.of_forall fun t => (hasDerivAt_id' t).sub_const a)
      (Eventually.of_forall fun _ => one_ne_zero) ?_ ?_ ?_
    · simpa only [show P.H a = 0 by simp [Path.H,hx]] using
        (h.H.continuousWithinAt (s := {a}ᶜ)).tendsto
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a)).sub_const a
    simpa only [div_one,div_eq_mul_inv,inv_one,mul_one,Function.comp_def] using
      (h.B_limit hx).pos_mul_atTop P.k_pos (tendsto_inv_nhdsGT_zero.comp hr)
  filter_upwards [u.eventually (eventually_gt_atTop 0)] with t ht
  exact left_ne_zero_of_mul (show P.H t * (t-a)⁻¹ ≠ 0 by rw [←div_eq_mul_inv]; exact ht.ne')

/-- On either side of the collision, (H²)' / r' = 2 B. -/
lemma Through.ratio (h : P.Through a) (hx : P.X a = 0) :
    Tendsto (fun t => P.H t^2 / P.r t) (𝓝[≠] a) (𝓝 (2*P.k)) := by
  have hd : ∀ᶠ t in 𝓝[≠] a,
      HasDerivAt (fun t => P.H t^2) (2 * P.H t * (P.B t / P.r t)) t := by
    filter_upwards [h.near] with t o
    simpa using o.radial_force.fun_pow 2
  have g : ∀ᶠ t in 𝓝[≠] a, HasDerivAt P.r ((P.r t)⁻¹*P.H t) t :=
    h.near.mono fun _ o => o.radial
  have hn := h.near.and (h.stretch hx)
  refine HasDerivAt.lhopital_zero_nhdsNE hd g
    (hn.mono fun t o => mul_ne_zero (inv_ne_zero o.1.pos.ne') o.2) ?_ ?_ ?_
  · simpa [Path.H,hx] using (h.H.continuousWithinAt (s := {a}ᶜ)).tendsto.pow 2
  · simpa [Path.r,hx] using (h.r.continuousWithinAt (s := {a}ᶜ)).tendsto
  refine ((h.B_limit hx).const_mul 2).congr' ?_
  filter_upwards [hn] with t o
  have hr := o.1.pos
  have hp := o.2
  field_simp

/-- Cubing H and squaring the result gives the two-thirds law
without choosing an auxiliary time, a root of the gap, or a plane. -/
theorem Through.impact (h : P.Through a) (hx : P.X a = 0) :
    Tendsto (fun t => P.r t^3 / (t-a)^2) (𝓝[≠] a) (𝓝 (9*(P.k/2))) := by
  have k := P.k_pos
  have hf : ∀ᶠ t in 𝓝[≠] a,
      HasDerivAt (fun t => P.H t^3) (3 * (P.H t^2 / P.r t) * P.B t) t := by
    filter_upwards [h.near] with t o
    convert! o.radial_force.pow 3 using 1
    norm_num
    ring
  have hd : ∀ᶠ t in 𝓝[≠] a, HasDerivAt (fun s => s-a) (1:ℝ) t :=
    Eventually.of_forall fun t => (hasDerivAt_id' t).sub_const a
  have l : Tendsto (fun t => P.H t^3 / (t-a)) (𝓝[≠] a) (𝓝 (3*(2*P.k)*P.k)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE hf hd (Eventually.of_forall fun _ => one_ne_zero) ?_ ?_ ?_
    · simpa [Path.H,hx] using (h.H.continuousWithinAt (s := {a}ᶜ)).tendsto.pow 3
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a)).sub_const a
    simpa only [div_one,show P.B a = P.k by simp [Path.B,Path.r,hx]] using
      ((h.ratio hx).const_mul 3).mul (h.B.continuousWithinAt (s := {a}ᶜ)).tendsto
  have w := (l.pow 2).div ((h.ratio hx).pow 3) (by positivity)
  rw [show (3*(2*P.k)*P.k)^2 / (2*P.k)^3 = 9*(P.k/2) by field_simp; ring] at w
  refine w.congr' ?_
  filter_upwards [h.near,h.stretch hx,eventually_mem_nhdsWithin] with t o n hn
  have ht := sub_ne_zero.mpr (show t ≠ a from hn)
  have hr := o.pos
  simp only [Pi.div_apply]
  field_simp

end ThreeBody.Space.Binary.Path
end
end

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Tidal.Ejection

variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

namespace Cycle

def masses (M : Masses) : Masses :=
  ⟨M.m₂,M.m₃,M.m₁,M.G,M.h₂,M.h₃,M.h₁,M.grav⟩

def labels (P : Triple3) : Triple3 := (P.2.1,P.2.2,P.1)

def next (f : ℝ → Triple3) : ℝ → Triple3 := fun t => labels (f t)

lemma cont : Continuous labels := continuous_snd.fst.prodMk
  (continuous_snd.snd.prodMk continuous_fst)

lemma total (M : Masses) : (masses M).total = M.total := by
  simp only [Masses.total,masses]
  ring

lemma center (M : Masses) (P : Triple3) :
    (masses M).center (labels P) = M.center P := by
  simp only [Masses.center,total,labels]
  unfold masses
  module

lemma spread (M : Masses) (P : Triple3) :
    (masses M).spread (labels P) = M.spread P := by
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,labels,total]
  rw [norm_sub_rev P.1 P.2.2,norm_sub_rev P.1 P.2.1]
  unfold masses
  ring

lemma energy (M : Masses) (P Z : Triple3) :
    (masses M).energyOf (labels P) (labels Z) = M.energyOf P Z := by
  rw [Masses.energyOf,spread,Masses.energyOf]
  simp only [Masses.binding,labels]
  rw [norm_sub_rev P.1 P.2.2,norm_sub_rev P.1 P.2.1]
  unfold masses
  ring

lemma reverse_pair (x y : E) : pull (x-y) = -pull (y-x) := by
  rw [←neg_sub y x,pull,norm_neg,pull,smul_neg]

lemma accel (M : Masses) (P : Triple3) :
    (masses M).accel (labels P) = labels (M.accel P) := by
  simp only [Masses.accel,masses,labels]
  rw [reverse_pair P.1 P.2.1,reverse_pair P.1 P.2.2]
  apply Prod.ext
  · dsimp only; module
  apply Prod.ext <;> dsimp only <;> module

lemma ordinary (P : Triple3) : Sundman.ordinary (labels P) ↔ Sundman.ordinary P := by
  rw [ordinary_edges,ordinary_edges]
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

lemma deriv_labels (h : HasDerivAt f Z t) :
    HasDerivAt (next f) (labels Z) t :=
  h.snd.fst.prodMk (h.snd.snd.prodMk h.fst)

lemma regular (A : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (next f t)) :
    (masses M).energyOf (next f t) (deriv (next f) t) = e ∧
    DifferentiableAt ℝ (next f) t ∧
    HasDerivAt (deriv (next f)) ((masses M).accel (next f t)) t := by
  have hj := (ordinary _).mp ho
  have hg := A.laws t ht
  obtain ⟨he,hd,ha⟩ := hg.regular hj
  have hh := deriv_labels hd.hasDerivAt
  refine ⟨by rw [hh.deriv,next,energy,he],hh.differentiableAt,?_⟩
  rw [show (masses M).accel (next f t) = labels (M.accel (f t)) from accel M _]
  apply (deriv_labels ha).congr_of_eventuallyEq
  filter_upwards [A.near ht,Sundman.ordinary_near hg.cont hj] with u hu hv
  exact (deriv_labels (hu.regular hv).2.1.hasDerivAt).deriv

theorem flight (A : Flight M e D f) : Flight (masses M) e D (next f) := by
  refine ⟨A.isOpen,A.interval,A.origin,?_⟩
  intro t ht
  have hx := A.laws t ht
  refine ⟨by rw [next,spread];exact hx.apart,cont.continuousAt.comp hx.cont,?_,
    regular A ht,hx.second,hx.last,hx.first⟩
  simp only [next,center]
  exact hx.center

end Cycle
end ThreeBody.Space.Tidal.Ejection
end
end

/-! ## From the particle variables to the two relative coordinates -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Binary
open Clock Tidal.Ejection
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {t e C : ℝ} {d : E}

def outside (M : Masses) (q : Triple3) :=
  -(leftGap q + (M.m₃ / (M.m₂+M.m₃)) • rightGap q)

def frame (M : Masses) (e : ℝ) (f : ℝ → Triple3) (d : E) : Path :=
  ⟨M,e,fun s => rightGap (f s),fun s => outside M (f s),d⟩

lemma frame_R : (frame M e f d).R t = (f t).1 - (f t).2.1 := by
  simp only [Path.R,frame,outside,leftGap,Path.c,Path.pair]
  module

lemma frame_S : (frame M e f d).S t = (f t).1 - (f t).2.2 := by
  have e : M.m₂/(M.m₂+M.m₃) = 1 - M.m₃/(M.m₂+M.m₃) := by
    have hp := add_pos M.h₂ M.h₃
    field_simp
    ring
  simp only [Path.S,frame,outside,leftGap,rightGap,Path.b,Path.pair,e]
  module

lemma size_gaps (M : Masses) (u x : E) :
    M.m₁*M.m₂/M.total * ⟪u,u⟫ + M.m₂*M.m₃/M.total * ⟪x,x⟫ +
      M.m₁*M.m₃/M.total * ⟪u+x,u+x⟫ =
    M.m₂*M.m₃/(M.m₂+M.m₃)*‖x‖^2 +
      M.m₁*(M.m₂+M.m₃)/M.total * ‖u + (M.m₃/(M.m₂+M.m₃)) • x‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right]
  have h₁ := M.total_pos
  have h₂ := add_pos M.h₂ M.h₃
  field_simp
  unfold Masses.total
  ring

lemma size (M : Masses) (q : Triple3) :
    M.spread q = M.m₂*M.m₃/(M.m₂+M.m₃)*‖rightGap q‖^2 +
      M.m₁*(M.m₂+M.m₃)/M.total * ‖outside M q‖^2 := by
  rw [Masses.spread,Masses.relative,←gap_sum q,outside,norm_neg]
  exact size_gaps M (leftGap q) (rightGap q)

lemma weight (M : Masses) (q : Triple3) :
    (M.m₂+M.m₃) • outside M q =
      M.total • q.1 - (M.m₁ • q.1 + M.m₂ • q.2.1 + M.m₃ • q.2.2) := by
  rw [outside,smul_neg,smul_add,smul_smul,
    mul_div_cancel₀ _ (add_pos M.h₂ M.h₃).ne']
  unfold leftGap rightGap Masses.total
  module

lemma center (M : Masses) (q : Triple3) :
    outside M q = (M.m₂+M.m₃)⁻¹ • (M.total • (q.1 - M.center q)) := by
  rw [smul_sub,Masses.center,smul_inv_smul₀ M.total_pos.ne',←weight,
    inv_smul_smul₀ (add_pos M.h₂ M.h₃).ne']

lemma base_rate {Z : Triple3} (h : HasDerivAt f Z t) :
    HasDerivAt (frame M e f d).X (rightGap Z) t ∧
      HasDerivAt (frame M e f d).Y (outside M Z) t := by
  have a := (ContinuousLinearMap.fst ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h
  have bc := (ContinuousLinearMap.snd ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h
  have b := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t bc
  have c := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t bc
  have x := c.sub b
  exact ⟨x,((b.sub a).add (x.const_smul (M.m₃ / (M.m₂+M.m₃)))).neg⟩

lemma paired (M : Masses) (q : Triple3) :
    M.m₁ • (M.accel q).1 + M.m₂ • (M.accel q).2.1 + M.m₃ • (M.accel q).2.2 = 0 := by
  simp only [Masses.accel]
  module

lemma forces :
    rightGap (M.accel (f t)) = (-(frame M e f d).k * ((frame M e f d).r t)⁻¹^3) •
        (frame M e f d).X t + (frame M e f d).F t ∧
    outside M (M.accel (f t)) = (frame M e f d).Q t := by
  constructor
  · simp only [Path.F,Path.z,Path.u,frame_R,frame_S]
    simp only [frame,Path.r,Path.k,Path.pair,rightGap,Masses.accel]
    rw [Cycle.reverse_pair (f t).2.1 (f t).1,Cycle.reverse_pair (f t).2.2 (f t).1]
    simp only [pull,inv_pow]
    module
  rw [← inv_smul_smul₀ (add_pos M.h₂ M.h₃).ne' (outside M _),weight,paired,sub_zero]
  simp only [Path.Q,Path.u,Path.z,frame_R,frame_S]
  simp only [frame,Path.b,Path.c,Path.pair,Masses.accel]
  rw [Cycle.reverse_pair (f t).2.1 (f t).1,Cycle.reverse_pair (f t).2.2 (f t).1]
  simp only [pull,inv_pow,div_eq_mul_inv]
  module

lemma potential :
    M.binding (f t) = (frame M e f d).μ*(frame M e f d).k*((frame M e f d).r t)⁻¹ +
      (frame M e f d).U t := by
  have h : (frame M e f d).μ * (frame M e f d).k = M.G*M.m₂*M.m₃ := by
    simp only [frame,Path.μ,Path.k,Path.pair]
    have hp := add_pos M.h₂ M.h₃
    field_simp
  rw [h,Masses.binding,Path.U,Path.u,Path.z,frame_R,frame_S,
    norm_sub_rev (f t).1 (f t).2.1,norm_sub_rev (f t).1 (f t).2.2]
  simp only [frame,Path.r,rightGap,div_eq_mul_inv]
  ring

end ThreeBody.Space.Binary
end
end

/-! ## Recognizing an ordinary date -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Binary
open Clock Tidal.Ejection
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {t e C : ℝ} {d : E}

/-- These identities use only the ordinary acceleration and energy laws
on a neighborhood of the observation. -/
lemma regular (A : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    (frame M e f d).Ordinary t := by
  let P := frame M e f d
  obtain ⟨he,hv,ha⟩ := (A.laws t ht).regular ho
  obtain ⟨fx,fy⟩ := base_rate (M := M) (e := e) (d := d) hv.hasDerivAt
  obtain ⟨ax,ay⟩ := base_rate (M := M) (e := e) (d := d) ha
  have vx : P.v t = rightGap (deriv f t) := fx.deriv
  have vy : P.w t = outside M (deriv f t) := fy.deriv
  have ne : ∀ᶠ s in 𝓝 t, P.v s = rightGap (deriv f s) ∧ P.w s = outside M (deriv f s) := by
    filter_upwards [A.near ht,Sundman.ordinary_near (A.laws t ht).cont ho] with s hs hn
    obtain ⟨x,y⟩ := base_rate (M := M) (e := e) (d := d) (hs.regular hn).2.1.hasDerivAt
    exact ⟨x.deriv,y.deriv⟩
  rw [ordinary_edges] at ho
  have a₁ : HasDerivAt P.v (rightGap (M.accel (f t))) t :=
    ax.congr_of_eventuallyEq (ne.mono fun _ z => z.1)
  have a₂ : HasDerivAt P.w (outside M (M.accel (f t))) t :=
    ay.congr_of_eventuallyEq (ne.mono fun _ z => z.2)
  rw [(forces (M := M) (e := e) (f := f) (d := d)).1] at a₁
  rw [(forces (M := M) (e := e) (f := f) (d := d)).2] at a₂
  refine ⟨ho.2.1,?_,?_,fx.differentiableAt.hasDerivAt,fy.differentiableAt.hasDerivAt,a₁,a₂,?_⟩
  · rw [frame_R]
    exact sub_ne_zero.mpr (sub_ne_zero.mp ho.1).symm
  · rw [frame_S]; exact ho.2.2
  rw [Masses.energyOf,size,potential (e := e) (d := d),←vx,←vy] at he
  change (P.μ * ‖P.v t‖^2 + P.ν * ‖P.w t‖^2)/2 - (P.μ*P.k*(P.r t)⁻¹ + P.U t) = P.e at he
  change ‖P.v t‖^2 = 2*P.h t + 2*P.k*(P.r t)⁻¹
  apply mul_right_cancel₀ P.μ_pos.ne'
  rw [add_mul,mul_assoc 2 (P.h t),Path.h,div_mul_cancel₀ _ P.μ_pos.ne']
  linear_combination 2*he

def Separated (q : Triple3) : Prop := q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2

lemma Separated.ordinary {q : Triple3} (h : Separated q) :
    rightGap q ≠ 0 ↔ Sundman.ordinary q := by
  rw [ordinary_edges]
  exact ⟨fun e => ⟨sub_ne_zero.mpr h.1.symm,e,sub_ne_zero.mpr h.2⟩,fun z => z.2.1⟩

lemma through (A : Flight M e D f) (ht : t ∈ D) (h : Separated (f t)) :
    ∃ d, (frame M e f d).Through t := by
  have law := A.laws t ht
  have hx : ContinuousAt (fun s => rightGap (f s)) t :=
    law.cont.snd.snd.sub law.cont.snd.fst
  have reg : ∀ᶠ s in 𝓝 t, Separated (f s) := by
    filter_upwards [(law.cont.fst.sub law.cont.snd.fst).eventually_ne (sub_ne_zero.mpr h.1),
       (law.cont.fst.sub law.cont.snd.snd).eventually_ne (sub_ne_zero.mpr h.2)] with s h1 h2
    exact ⟨sub_ne_zero.mp h1,sub_ne_zero.mp h2⟩
  have info : ∃ d : E, DifferentiableAt ℝ (fun s => (f s).1) t ∧
      (∀ᶠ u in 𝓝[≠] t, rightGap (f u) ≠ 0) ∧
      (rightGap (f t) = 0 →
       Tendsto (fun s => unitEdge (rightGap (f s))) (𝓝[≠] t) (𝓝 d)) := by
    by_cases e : rightGap (f t) = 0
    · obtain ⟨hs,d,hd,hlim⟩ := law.second (sub_eq_zero.mp e).symm
      have hn : d ≠ 0 := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
      refine ⟨d,hs,?_,fun _ => hlim⟩
      filter_upwards [hlim.eventually (isOpen_ne.mem_nhds hn)] with s nz
      intro hs
      apply nz
      change unitEdge (rightGap (f s)) = 0
      simp [unitEdge,hs]
    exact ⟨0,(law.regular (h.ordinary.mp e)).2.1.fst,
      (hx.eventually_ne e).filter_mono nhdsWithin_le_nhds,fun hn => (e hn).elim⟩
  obtain ⟨d,hs,hn,hd⟩ := info
  refine ⟨d,hx,?_,?_,?_,fun ne => regular A ht (h.ordinary.mp ne),?_,hd⟩
  · change DifferentiableAt ℝ (fun s => outside M (f s)) t
    simp only [center]
    exact ((hs.sub law.center).const_smul M.total).const_smul (M.m₂+M.m₃)⁻¹
  · rw [frame_R]
    exact sub_ne_zero.mpr h.1
  · rw [frame_S]
    exact sub_ne_zero.mpr h.2
  filter_upwards [hn,reg.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (A.isOpen.mem_nhds ht)] with s n sep mem
  exact regular A mem (sep.ordinary.mp n)

end ThreeBody.Space.Binary
end
end

/-! ## The observable gap and both cusps in the original frame -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal.Ejection
variable {M : Masses} {a b c e t : ℝ} {D : Set ℝ} {f : ℝ → Triple3}
  {h v w : ℝ → E}

lemma mass_center (M : Masses) (q : Bodies E) :
    M.total • M.center q = M.m₁ • q.1 + M.m₂ • q.2.1 + M.m₃ • q.2.2 := by
  rw [Masses.center,smul_inv_smul₀ M.total_pos.ne']

lemma singular_slope (hp : 0 < a) (hz : h t = 0)
    (hl : Tendsto (fun s => ‖h s‖^3 / (s-t)^2) (𝓝[≠] t) (𝓝 a)) :
    ¬DifferentiableAt ℝ h t := by
  intro hd
  have hh := (hd.hasDerivAt.tendsto_slope.norm.pow 2).mul
    (hd.continuousAt.norm.continuousWithinAt (s := {t}ᶜ)).tendsto
  have hj : Tendsto (fun s => ‖h s‖^3 / (s-t)^2) (𝓝[≠] t) (𝓝 0) := by
    rw [hz,norm_zero,mul_zero] at hh
    apply hh.congr'
    filter_upwards with s
    rw [slope_def_module,hz,sub_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow]
    ring
  exact hp.ne (tendsto_nhds_unique hj hl)

lemma cusp (ha : 0 < a) (hb : 0 < b) (hp : 0 < c) (he : v t = w t)
    (hv : DifferentiableAt ℝ (fun s => a • v s + b • w s) t)
    (hl : Tendsto (fun s => ‖w s - v s‖^3 / (s-t)^2) (𝓝[≠] t) (𝓝 c)) :
    ¬DifferentiableAt ℝ v t ∧ ¬DifferentiableAt ℝ w t := by
  have hs := singular_slope (h := fun s => w s - v s) hp (sub_eq_zero.mpr he.symm) hl
  constructor
  · intro hd
    apply hs
    have hh : (fun s => w s - v s) =
        (fun s => b⁻¹ • ((a • v s + b • w s) - (a+b) • v s)) := by
      funext s
      rw [show a • v s + b • w s - (a+b) • v s = b • (w s - v s) by module,
        inv_smul_smul₀ hb.ne']
    rw [hh]
    exact (hv.sub (hd.const_smul (a+b))).const_smul b⁻¹
  intro hd
  apply hs
  have hh : (fun s => w s - v s) =
      (fun s => a⁻¹ • ((a+b) • w s - (a • v s + b • w s))) := by
    funext s
    rw [show (a+b) • w s - (a • v s + b • w s) = a • (w s - v s) by module,
      inv_smul_smul₀ ha.ne']
  rw [hh]
  exact ((hd.const_smul (a+b)).sub hv).const_smul a⁻¹

lemma pair_diff (G : Physical M e f t) (hd : DifferentiableAt ℝ h t)
    (he : ∀ s, M.total • M.center (f s) = a • v s + b • w s + c • h s) :
    DifferentiableAt ℝ (fun s => a • v s + b • w s) t := by
  have hh : (fun s => a • v s + b • w s) =
      fun s => M.total • M.center (f s) - c • h s := by
    funext s
    rw [he,add_sub_cancel_right]
  rw [hh]
  exact (G.center.const_smul M.total).sub (hd.const_smul c)

theorem Flight.impact₂ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).2.1 = (f t).2.2) :
    Tendsto (fun u => ‖(f u).2.2 - (f u).2.1‖^3 / (u-t)^2)
      (𝓝[≠] t) (𝓝 (9*(M.G*(M.m₂+M.m₃)/2))) := by
  have ne : (f t).1 ≠ (f t).2.1 := by
    intro h
    have k := (A.laws t ht).apart
    simp [Masses.spread,Masses.relative,←ha,←h] at k
  obtain ⟨d,o⟩ := Binary.through A ht ⟨ne,ne.trans_eq ha⟩
  exact o.impact (sub_eq_zero.mpr ha.symm)

theorem Flight.cusp₂ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).2.1 = (f t).2.2) :
    ¬DifferentiableAt ℝ (fun s => (f s).2.1) t ∧
    ¬DifferentiableAt ℝ (fun s => (f s).2.2) t := by
  have G := A.laws t ht
  refine cusp M.h₂ M.h₃ ?_ ha ?_ (A.impact₂ ht ha)
  · exact mul_pos (by norm_num) (div_pos (mul_pos M.grav (add_pos M.h₂ M.h₃)) (by norm_num))
  apply pair_diff (c := M.m₁) G (G.second ha).1
  intro s
  rw [mass_center]
  abel

theorem Flight.impact₁ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).1 = (f t).2.1) :
    Tendsto (fun u => ‖(f u).2.1 - (f u).1‖^3 / (u-t)^2)
      (𝓝[≠] t) (𝓝 (9*(M.G*(M.m₁+M.m₂)/2))) := by
  exact (Cycle.flight (Cycle.flight A)).impact₂ ht ha

theorem Flight.cusp₁ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).1 = (f t).2.1) :
    ¬DifferentiableAt ℝ (fun s => (f s).1) t ∧
    ¬DifferentiableAt ℝ (fun s => (f s).2.1) t := by
  exact (Cycle.flight (Cycle.flight A)).cusp₂ ht ha

theorem Flight.impact₃ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).2.2 = (f t).1) :
    Tendsto (fun u => ‖(f u).1 - (f u).2.2‖^3 / (u-t)^2)
      (𝓝[≠] t) (𝓝 (9*(M.G*(M.m₃+M.m₁)/2))) := by
  exact (Cycle.flight A).impact₂ ht ha

theorem Flight.cusp₃ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).2.2 = (f t).1) :
    ¬DifferentiableAt ℝ (fun s => (f s).2.2) t ∧
    ¬DifferentiableAt ℝ (fun s => (f s).1) t := by
  exact (Cycle.flight A).cusp₂ ht ha

/-- Differentiability at the launch already excludes binary contact there. -/
theorem MaximalFlight.regular_launch {X V : Triple3} (H : MaximalFlight M X V D f) :
    Sundman.ordinary X := by
  rw [←H.position,ordinary_edges]
  have v := H.velocity.differentiableAt
  have a := H.flight
  exact ⟨fun he => (a.cusp₁ a.origin (sub_eq_zero.mp he).symm).1 v.fst,
    fun he => (a.cusp₂ a.origin (sub_eq_zero.mp he).symm).1 v.snd.fst,
    fun he => (a.cusp₃ a.origin (sub_eq_zero.mp he).symm).1 v.snd.snd⟩

end ThreeBody.Space
end
end
