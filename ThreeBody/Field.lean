module

public import ThreeBody.Ejection
public import Mathlib.Analysis.ODE.ExistUnique

/-! # Newton's vector field with a displacement regularization parameter -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

abbrev Phase (E : Type*) := (E × E) × (E × E)

namespace Euler

def Path.state (P : Path E) (t : ℝ) : Phase E := ((P.x t,P.y t),(P.v t,P.w t))

variable (D : Euler ι)

def distSq (δ : ℝ) (x y : E) (i : ι) := δ + D.sep x y i ^ 2
def soft (δ : ℝ) (x y : E) := ∑ i, D.c i / Real.sqrt (D.distSq δ x y i)
def weight (δ k : ℝ) (x y : E) (i : ι) :=
  k * D.c i / Real.sqrt (D.distSq δ x y i)^3

def matrix (δ k : ℝ) (x y : E) : Form :=
  ⟨∑ i, D.weight δ k x y i, ∑ i, D.weight δ k x y i * D.z i,
    ∑ i, D.weight δ k x y i * D.z i ^ 2⟩

def field (δ k : ℝ) (p : Phase E) : Phase E :=
  (p.2, (- (D.matrix δ k p.1.1 p.1.2).X p.1.1 p.1.2,
         - (D.matrix δ k p.1.1 p.1.2).Y p.1.1 p.1.2))

lemma soft_zero (x y : E) : D.soft 0 x y = D.V x y := by
  simp [soft,distSq,sep,V,Real.sqrt_sq]

lemma matrix_zero (x y : E) : D.matrix 0 1 x y = D.force x y := by
  simp [matrix,weight,distSq,force,lam,sep,Real.sqrt_sq]

lemma positive_dist {δ : ℝ} (hδ : 0 < δ) (x y : E) (i : ι) :
    0 < D.distSq δ x y i := add_pos_of_pos_of_nonneg hδ (sq_nonneg _)

lemma vector_smooth {δ k : ℝ} (p : Phase E)
    (hr : ∀ i, 0 < D.distSq δ p.1.1 p.1.2 i) :
    ContDiffAt ℝ 1 (D.field δ k) p := by
  have hw (i : ι) : ContDiffAt ℝ 1 (fun q : Phase E => D.weight δ k q.1.1 q.1.2 i) p := by
    have hd : ContDiffAt ℝ 1 (fun q : Phase E => D.distSq δ q.1.1 q.1.2 i) p := by
      have hh : ContDiffAt ℝ 1 (fun q : Phase E => q.1.1 + D.z i • q.1.2) p := by fun_prop
      exact contDiffAt_const.add (hh.norm_sq ℝ)
    exact contDiffAt_const.div ((hd.sqrt (hr i).ne').pow 3)
      (pow_ne_zero 3 (Real.sqrt_pos.mpr (hr i)).ne')
  have ha : ContDiffAt ℝ 1 (fun q : Phase E => (D.matrix δ k q.1.1 q.1.2).a) p :=
    ContDiffAt.sum (fun i _ => hw i)
  have hb : ContDiffAt ℝ 1 (fun q : Phase E => (D.matrix δ k q.1.1 q.1.2).b) p :=
    ContDiffAt.sum (fun i _ => (hw i).mul contDiffAt_const)
  have hc : ContDiffAt ℝ 1 (fun q : Phase E => (D.matrix δ k q.1.1 q.1.2).c) p :=
    ContDiffAt.sum (fun i _ => (hw i).mul contDiffAt_const)
  unfold field Form.X Form.Y
  fun_prop

end Euler

/-- Local Lipschitz uniqueness propagated through an open time interval. -/
lemma unique_phase {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {v : F → F} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hv : ∀ s ∈ Ioo a b, ContDiffAt ℝ 1 v (f s))
    (hf : ∀ s ∈ Ioo a b, HasDerivAt f (v (f s)) s)
    (hg : ∀ s ∈ Ioo a b, HasDerivAt g (v (g s)) s)
    (he : f t = g t) : EqOn f g (Ioo a b) := by
  have local_iff (s : ℝ) (hs : s ∈ Ioo a b) :
      ∀ᶠ u in 𝓝[Ioo a b] s, (f s = g s ↔ f u = g u) := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    by_cases h : f s = g s
    · obtain ⟨K,U,hU,hK⟩ := (hv s hs).exists_lipschitzOnWith
      have hloc : f =ᶠ[𝓝 s] g := by
        apply ODE_solution_unique_of_eventually (v := fun _ => v) (s := fun _ => U)
          (K := K) (Eventually.of_forall (fun _ => hK)) _ _ h
        · filter_upwards [Ioo_mem_nhds hs.1 hs.2,(hf s hs).continuousAt.preimage_mem_nhds hU]
            with u hu hu'
          exact ⟨hf u hu,hu'⟩
        · rw [h] at hU
          filter_upwards [Ioo_mem_nhds hs.1 hs.2,(hg s hs).continuousAt.preimage_mem_nhds hU]
            with u hu hu'
          exact ⟨hg u hu,hu'⟩
      exact hloc.mono (fun _ hh => iff_of_true h hh)
    · have hh := ((hf s hs).continuousAt.sub (hg s hs).continuousAt).eventually_ne
        (sub_ne_zero.mpr h)
      exact hh.mono (fun _ hh' => iff_of_false h (sub_ne_zero.mp hh'))
  intro u hu
  exact (isPreconnected_Ioo.induction₂ (fun x y => f x = g x ↔ f y = g y) local_iff
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ht hu).mp he

namespace Motion
variable {P Q : Path E} {T : ℝ} {D : Euler ι} (H : Motion D T P)
include H

lemma state_deriv (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt P.state (D.field 0 1 (P.state t)) t := by
  simp only [Euler.field,Path.state,D.matrix_zero]
  exact ((H.dx t ht).prodMk (H.dy t ht)).prodMk ((H.dv t ht).prodMk (H.dw t ht))

theorem state_unique (G : Motion D T Q) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (he : P.state t = Q.state t) : EqOn P.state Q.state (Ioo 0 T) := by
  apply unique_phase ht _ H.state_deriv G.state_deriv he
  intro s hs
  apply D.vector_smooth
  intro i
  rw [Euler.distSq,zero_add]
  exact sq_pos_of_pos (H.reg s hs i)

end Motion

end ThreeBody
