import DoubleGeometry
import DoubleResidue

/-! From algebraic primitives of the three pair characters to the
vanishing of all five planar and normal test coefficients. -/
namespace Three.DoublePair
noncomputable section
open ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitQuartic
open ExitTrace ExitHermite ExitGauge DoubleResidue ExitTable ExitLift
open Outward.Example ExitPlane ExitSpinPlane ExitSpinWeights ExitWave DoubleGeometry
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
  {s r : E} {i : K →+* E} {D : E → E}
  {a b h c q U V X Y W k l : K}

def num (a b h c q U V X Y W k l s : E) :=
  ExitPolar.binary a b h c q U V X Y W s + k*DoubleHermite.extra a b h c q s +
    (l-k)*last a b h c q s

theorem pair (p : ExitGauge.Frame R i D s) (n : sep a b h) (t : q≠0)
    (z : r^2=size (i a) (i b) (i h) s) (o : r≠0)
    (e : made D (num (i a) (i b) (i h) (i c) (i q) (i U) (i V) (i X) (i Y)
      (i W) (i k) (i l) s/r^3)) : l=k ∧ W= -k*((a+b)*c+h*q) := by
  have u := e.sub p.law (ExitDrift.subtract p n.1 z o c q U V X Y W)
  have y : made D (full (i a) (i b) (i h) (i c) (i q) (i (V-U)) (i (X/a)) (i Y)
      (i W) (i k) (i l) s/r^3) := by
    convert! u using 1
    unfold full num
    ring
  obtain ⟨j,d,g⟩ := p.base
  refine DoubleResidue.required (m:=V-U) (x:=X/a) (y:=Y) d p.law p.step p.fix n t
    (primitive g d p.law p.step p.fix z o ?_ y)
  have f (x : K) : i x∈j.fieldRange := ⟨_,d.base x⟩
  have w : s∈j.fieldRange := ⟨_,d.var⟩
  unfold full
  refine j.fieldRange.add_mem (j.fieldRange.add_mem (ExitGauge.mem d ..) ?_) ?_ <;>
    simp only [DoubleHermite.extra,last,ExitPair.crossTerm,size,radius] <;>
    repeat' first | apply j.fieldRange.sub_mem | apply j.fieldRange.mul_mem |
      apply j.fieldRange.add_mem | apply j.fieldRange.pow_mem | exact w | exact f _

def term (P : Diagram) (k : ℝ →+* K) (i : K →+* E) (s : E) (r : Edge → E)
    (X : Test K) (L : Edge → K) (e f : Edge) :=
  i (k (P.wt e f)) *
    (num (i (k (P.h e))) (i (k (P.h f))) (i (k (P.step e f))) (i (k (P.dot e f)))
      (i (k (P.area e f))) (i (X.u e)) (i (X.u f)) (i (X.x e)) (i (X.x f))
      (i (X.mix P k e f)) (i (L e)) (i (L f)) (s+i (k (P.pos e))) / (r e*r f)^3)

open RealPhase ExitCycle
lemma area_ne {b : Point} (p : Scalene b) {e f : Edge} (d : e≠f) :
    area b e f ≠ 0 := by
  rw [area,J,cyc,cyc,cycle_dot,direct_apply,direct_apply,scaled_cross,cross_scaled,
    mul_dot,mul_dot,axis,SpanSpace.direction,dot_mul]
  exact mul_ne_zero (by cases e <;> norm_num [orient])
    (mul_ne_zero (by cases f <;> norm_num [orient])
      (mul_ne_zero (inv_ne_zero ((length_pos_iff _).mpr p.open_area)) (ExitOff.area p d)))

variable {v : Point} {g : ℝ} {k₀ : ℝ →+* K} {ρ : Edge → E}

theorem detect (p : ExitGauge.Frame R i D s) (h : Scalene v) (b : DoubleBands.Bounds v) (a : g≠0)
    (q : Roots (i.comp k₀) s ρ (chart m v g).pos (chart m v g).heights)
    (T : Test K) (L : Edge → K) {e f : Edge} (d : e≠f)
    (u : made D (term (chart m v g) k₀ i s ρ T L e f)) :
    L f=L e ∧ T.Z e f = -L e*k₀ (weight v e f) := by
  have z : alt m v e ^ 2 ≠ alt m v f ^ 2 := by
    intro y
    have same := congrArg Real.sqrt y
    rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs] at same
    exact d (congrArg Prod.snd (b.separated h.open_area (a₁:=(false,e)) (a₂:=(false,f))
      (by simpa using same)))
  have n := ExitIsolated.extend_sep k₀ (ExitIsolated.diff_height (h:=(chart m v g).step e f)
    (live h m e) (live h m f) (.inr z))
  have w := (map_ne_zero i).mpr ((map_ne_zero k₀).mpr (ExitSpinWeights.nonzero h m a d))
  unfold term at u
  have r := pair (p.translate (k₀ ((chart m v g).pos e))) n
    ((map_ne_zero k₀).mpr (area_ne h d)) (ExitTable.double q e f)
    (mul_ne_zero (q.live e) (q.live f)) (u.cancel p.law (p.fix _) w)
  refine ⟨r.1,?_⟩
  have y := (div_eq_iff ((map_ne_zero k₀).mpr (mul_ne_zero (live h m e) (live h m f)))).mp r.2
  rw [y]
  simp only [DoubleGeometry.weight,DoubleGeometry.bracket,ExitSpinWeights.chart,
    Diagram.step,map_mul,map_add,map_sub]
  ring

inductive Ordered : Edge → Edge → Prop
  | xy : Ordered .x .y
  | xz : Ordered .x .z
  | yz : Ordered .y .z

lemma Ordered.ne {e f} (h : Ordered e f) : e≠f := by cases h <;> decide

theorem exclude (p : ExitGauge.Frame R i D s) (h : Scalene v) (b : DoubleBands.Bounds v) (a : g≠0)
    (q : Roots (i.comp k₀) s ρ (chart m v g).pos (chart m v g).heights)
    (T : Test K) (L : Edge → K) {Z : Edge → ℝ} {N : Edge → K}
    (zero : tri Z=0) (liveZ : Z≠0) (sum : tri N=0)
    (mix : ∀ e f,T.Z e f=DoubleSign.mixed k₀ Z N e f)
    (u : ∀ e f, Ordered e f → made D (term (chart m v g) k₀ i s ρ T L e f)) :
    L=0 ∧ N=0 := by
  have w (e f) (d : Ordered e f) := detect p h b a q T L d.ne (u e f d)
  have c (e) : L e=L .x := by
    cases e
    · rfl
    · exact (w _ _ .xy).1
    exact (w _ _ .xz).1
  have t (e f) (d : Ordered e f) :
      DoubleSign.mixed k₀ Z N e f= -L .x*k₀ (DoubleGeometry.weight v e f) := by
    rw [←mix,(w e f d).2,c e]
  obtain ⟨x,y,z⟩ := DoubleGeometry.signs h b
  have r := DoubleSign.exclude k₀ zero liveZ sum x y z (t _ _ .xy) (t _ _ .xz) (t _ _ .yz)
  exact ⟨funext (fun e => (c e).trans r.1),r.2⟩

end
end Three.DoublePair
