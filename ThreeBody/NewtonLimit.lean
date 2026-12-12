module

public import ThreeBody.VelocityLimit

/-! # Passing Newton's equations and spin through a singular limit -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
variable {D : Euler ι} {P : Path E} {δ k T : ℝ}


variable {α : Type*} {f : Filter α} {x y : α → E} {p q : E} {d l : α → ℝ}

lemma safe_zero (h : D.Regular p q) (i : ι) : 0 < D.distSq 0 p q i := by
  rw [Euler.distSq,zero_add]
  exact sq_pos_of_pos (h i)

lemma radius_limit (_h : D.Regular p q) (hd : Tendsto d f (𝓝 0))
    (hx : Tendsto x f (𝓝 p)) (hy : Tendsto y f (𝓝 q)) (i : ι) :
    Tendsto (fun n => Real.sqrt (D.distSq (d n) (x n) (y n) i)) f
      (𝓝 (Real.sqrt (D.distSq 0 p q i))) :=
  (hd.add ((hx.add (hy.const_smul (D.z i))).norm.pow 2)).sqrt

lemma soft_limit (h : D.Regular p q) (hd : Tendsto d f (𝓝 0))
    (hx : Tendsto x f (𝓝 p)) (hy : Tendsto y f (𝓝 q)) :
    Tendsto (fun n => D.soft (d n) (x n) (y n)) f (𝓝 (D.soft 0 p q)) := by
  apply tendsto_finsetSum
  intro i _
  exact tendsto_const_nhds.div (radius_limit h hd hx hy i)
    (Real.sqrt_pos.mpr (safe_zero h i)).ne'

lemma acceleration_limit (h : D.Regular p q) (hd : Tendsto d f (𝓝 0))
    (hl : Tendsto l f (𝓝 k)) (hx : Tendsto x f (𝓝 p)) (hy : Tendsto y f (𝓝 q)) :
    Tendsto (fun n => -(D.matrix (d n) (l n) (x n) (y n)).X (x n) (y n)) f
        (𝓝 (-(D.matrix 0 k p q).X p q)) ∧
    Tendsto (fun n => -(D.matrix (d n) (l n) (x n) (y n)).Y (x n) (y n)) f
        (𝓝 (-(D.matrix 0 k p q).Y p q)) := by
  have hw (i : ι) : Tendsto (fun n => D.weight (d n) (l n) (x n) (y n) i) f
      (𝓝 (D.weight 0 k p q i)) :=
    (hl.mul_const (D.c i)).div ((radius_limit h hd hx hy i).pow 3)
      (pow_ne_zero _ (Real.sqrt_pos.mpr (safe_zero h i)).ne')
  have ha := tendsto_finsetSum Finset.univ fun i _ => hw i
  have hb := tendsto_finsetSum Finset.univ fun i _ => (hw i).mul_const (D.z i)
  have hc := tendsto_finsetSum Finset.univ fun i _ => (hw i).mul_const (D.z i ^ 2)
  exact ⟨((ha.smul hx).add (hb.smul hy)).neg,((hb.smul hx).add (hc.smul hy)).neg⟩

variable {Q : ℕ → Path E} {d' l' : ℕ → ℝ} {M : ℝ}

/-- The physical interval is rescaled to the unit interval. The limit may be collinear. -/
structure Convergence (D : Euler ι) (k : ℝ) (P : Path E) (Q : ℕ → Path E) : Prop where
  pos : 0 < k
  flow : ∀ t ∈ inside, Dynamics D 0 k P t
  spread : Spread P.x P.y
  still : ∀ t ∈ inside, ∀ u z, spin P u z t = 0
  x : ∀ t ∈ unit, Tendsto (fun n => (Q n).x t) atTop (𝓝 (P.x t))
  y : ∀ t ∈ unit, Tendsto (fun n => (Q n).y t) atTop (𝓝 (P.y t))
  v : ∀ t ∈ inside, Tendsto (fun n => (Q n).v t) atTop (𝓝 (P.v t))
  w : ∀ t ∈ inside, Tendsto (fun n => (Q n).w t) atTop (𝓝 (P.w t))

lemma Convergence.reg (H : Convergence D k P Q) {t : ℝ} (ht : t ∈ inside) :
    D.Regular (P.x t) (P.y t) := by
  intro i
  have hi := (H.flow t ht).safe i
  rw [Euler.distSq,zero_add] at hi
  exact lt_of_le_of_ne (norm_nonneg _) (fun he => (ne_of_gt hi) (by
    rw [Euler.sep,← he,zero_pow (by decide : 2 ≠ 0)]))

lemma Convergence.fan (H : Convergence D k P Q) (hr : Unaligned P 1) :
    Fan D 0 k 1 P := ⟨H.pos,H.flow,hr,H.still⟩

def liftPath (x y : ℝ → E) : Path E := ⟨x,y,deriv x,deriv y⟩

theorem newton_limit [CompleteSpace E] {X Y : ℝ → E}
    (H : ∀ n, Fan D (d' n) (l' n) 1 (Q n))
    (hd : ∀ n, 0 ≤ d' n) (hm : 0 ≤ M)
    (hx : ∀ n, Modulus M (Q n).x) (hy : ∀ n, Modulus M (Q n).y)
    (hx' : ∀ t ∈ unit, Tendsto (fun n => (Q n).x t) atTop (𝓝 (X t)))
    (hy' : ∀ t ∈ unit, Tendsto (fun n => (Q n).y t) atTop (𝓝 (Y t)))
    (hjx : ∀ t ∈ inside, Joint (fun n => (Q n).x) t (X t))
    (hjy : ∀ t ∈ inside, Joint (fun n => (Q n).y) t (Y t))
    (hd' : Tendsto d' atTop (𝓝 0)) (hl : Tendsto l' atTop (𝓝 k)) (hk : 0 < k) :
    Convergence D k (liftPath X Y) Q := by
  have hr (t : ℝ) (ht : t ∈ inside) := regular_limit H hd hm ht hx hy
    (hjx t ht).point (hjy t ht).point hd' hl hk
  have hg (t : ℝ) (ht : t ∈ inside) := acceleration_limit (hr _ ht)
    (hd'.comp (tendsto_fst (g := 𝓝 t))) (hl.comp tendsto_fst) (hjx _ ht) (hjy _ ht)
  have hv (t : ℝ) (ht : t ∈ inside) := position_deriv ht
    (g := fun n s => -(D.matrix (d' n) (l' n) ((Q n).x s) ((Q n).y s)).X ((Q n).x s) ((Q n).y s))
    (hg _ ht).1 (fun n s hs => ((H n).flow s hs).dx) (fun n s hs => ((H n).flow s hs).dv)
    (fun s hs => (hjx s hs).point)
  have hw (t : ℝ) (ht : t ∈ inside) := position_deriv ht
    (g := fun n s => -(D.matrix (d' n) (l' n) ((Q n).x s) ((Q n).y s)).Y ((Q n).x s) ((Q n).y s))
    (hg _ ht).2 (fun n s hs => ((H n).flow s hs).dy) (fun n s hs => ((H n).flow s hs).dw)
    (fun s hs => (hjy s hs).point)
  refine ⟨hk,?_,Spread.limit (fun n => (H n).spread) (fun t ht => (hjx t ht).point)
    (fun t ht => (hjy t ht).point),?_,hx',hy',fun t ht => (hv t ht).2.point,
    fun t ht => (hw t ht).2.point⟩
  · intro t ht
    refine ⟨safe_zero (hr t ht),(hv t ht).1,(hw t ht).1,?_,?_⟩
    · exact Joint.deriv ht
        (v := fun n s => -(D.matrix (d' n) (l' n) ((Q n).x s) ((Q n).y s)).X
          ((Q n).x s) ((Q n).y s))
        (hg t ht).1
        (fun n s hs => ((H n).flow s hs).dv) (fun s hs => (hv s hs).2.point)
    · exact Joint.deriv ht
        (v := fun n s => -(D.matrix (d' n) (l' n) ((Q n).x s) ((Q n).y s)).Y
          ((Q n).x s) ((Q n).y s))
        (hg t ht).2
        (fun n s hs => ((H n).flow s hs).dw) (fun s hs => (hw s hs).2.point)
  intro t ht u z
  have fx := (hjx t ht).point
  have fy := (hjy t ht).point
  have fv := (hv t ht).2.point
  have fw := (hw t ht).2.point
  have hh : Tendsto (fun n => spin (Q n) u z t) atTop (𝓝 (spin (liftPath X Y) u z t)) :=
    ((((fx.inner tendsto_const_nhds).mul (fv.inner tendsto_const_nhds)).add
      ((fy.inner tendsto_const_nhds).mul (fw.inner tendsto_const_nhds))).sub
      ((fv.inner tendsto_const_nhds).mul (fx.inner tendsto_const_nhds))).sub
      ((fw.inner tendsto_const_nhds).mul (fy.inner tendsto_const_nhds))
  exact tendsto_nhds_unique hh (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => ((H n).still t ht u z).symm))

end Variational

end ThreeBody
