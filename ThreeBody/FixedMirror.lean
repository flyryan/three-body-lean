module

public import ThreeBody.FixedVariation
public import ThreeBody.Fan

/-! # Full rank and zero rotation along fixed-time smoothed minimizers -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
open MeasureTheory
namespace Variational.Fixed
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {p q : E} {δ : ℝ} {P : Path E} {A B : ℝ → ℝ}
lemma soft_iso (D : Euler ι) (R : E ≃ₗᵢ[ℝ] E) (x y : E) (δ : ℝ) :
    D.soft δ (R x) (R y) = D.soft δ x y := by
  simp only [Euler.soft,Euler.distSq,Euler.sep,← map_smul,← map_add,R.norm_map]

lemma matrix_iso (D : Euler ι) (R : E ≃ₗᵢ[ℝ] E) (x y : E) (δ k : ℝ) :
    D.matrix δ k (R x) (R y) = D.matrix δ k x y := by
  simp only [Euler.matrix,Euler.weight,Euler.distSq,Euler.sep,← map_smul,← map_add,R.norm_map]

lemma potential_mirror (D : Euler ι) (R : E ≃ₗᵢ[ℝ] E) (x y : ℝ → E) (c δ : ℝ) :
    potential D δ (mirror R c x) (mirror R c y) = potential D δ x y := by
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t < c <;> simp only [mirror,ht,ite_true,ite_false,soft_iso]

lemma rotate_solution {P : Path E} {t k : ℝ} (h : Dynamics D δ k P t) (hδ : 0 < δ)
    (R : E ≃ₗᵢ[ℝ] E) : Dynamics D δ k (rotate R P) t := by
  refine ⟨D.positive_dist hδ _ _,iso_deriv R h.dx,iso_deriv R h.dy,?_,?_⟩
  · simpa only [rotate,matrix_iso,Form.X,map_neg,map_add,map_smul] using iso_deriv R h.dv
  · simpa only [rotate,matrix_iso,Form.Y,map_neg,map_add,map_smul] using iso_deriv R h.dw

lemma Fit.reflect (F : Fit D p q δ P A B) (H : Best D p q δ (A 1) (B 1) P.x P.y)
    {c : ℝ} (hc : c ∈ inside) {R : E ≃ₗᵢ[ℝ] E}
    (hx : R (P.x c) = P.x c) (hy : R (P.y c) = P.y c) :
    Best D p q δ (A 1) (B 1) (mirror R c P.x) (mirror R c P.y) := by
  refine ⟨F.first.mirror_kinetic hc hx,F.second.mirror_kinetic hc hy,
    mirror_cont H.xc hx,mirror_cont H.yc hy,?_⟩
  intro K L x y h g
  rw [potential_mirror]
  exact H.least K L x y h g

lemma Fit.fixes [CompleteSpace E] (F : Fit D p q δ P A B)
    (H : Best D p q δ (A 1) (B 1) P.x P.y) (hδ : 0 < δ) {c : ℝ} (hc : c ∈ inside)
    (R : E ≃ₗᵢ[ℝ] E) (hx : R (P.x c) = P.x c) (hy : R (P.y c) = P.y c) :
    R p = p ∧ R q = q := by
  have G := F.reflect H hc hx hy
  obtain ⟨v,w,A',B',F',_,_⟩ := G.solve hδ
  let Q : Path E := ⟨mirror R c P.x,mirror R c P.y,v,w⟩
  have hQ (t : ℝ) (ht : t ∈ inside) : Dynamics D δ 1 Q t := F'.dynamics hδ t ht
  have hP (t : ℝ) (ht : t ∈ inside) : Dynamics D δ 1 (rotate R P) t :=
    rotate_solution (F.dynamics hδ _ ht) hδ R
  obtain ⟨s,hs,hsc⟩ := exists_between hc.1
  have hs' : s ∈ inside := ⟨hs,hsc.trans hc.2⟩
  have h1 : Q.x =ᶠ[𝓝 s] (rotate R P).x := by
    filter_upwards [gt_mem_nhds hsc] with t ht
    exact ite_eq_left ht
  have h2 : Q.y =ᶠ[𝓝 s] (rotate R P).y := by
    filter_upwards [gt_mem_nhds hsc] with t ht
    exact ite_eq_left ht
  have hv := (hQ s hs').dx.unique ((hP s hs').dx.congr_of_eventuallyEq h1)
  have hw := (hQ s hs').dy.unique ((hP s hs').dy.congr_of_eventuallyEq h2)
  have he : Q.state s = (rotate R P).state s := by
    simp only [Path.state,h1.eq_of_nhds,h2.eq_of_nhds,hv,hw]
  have hh := unique_phase hs' (v := D.field δ 1)
    (fun _ h => D.vector_smooth _ (hQ _ h).safe)
    (fun _ h => (hQ _ h).state) (fun _ h => (hP _ h).state) he
  have hx' : Q.x 1 = R (P.x 1) :=
    end_eq zero_lt_one G.xc.continuousOn (R.continuous.comp H.xc).continuousOn
      (fun _ h => congrArg (fun p => p.1.1) (hh h))
  have hy' : Q.y 1 = R (P.y 1) :=
    end_eq zero_lt_one G.yc.continuousOn (R.continuous.comp H.yc).continuousOn
      (fun _ h => congrArg (fun p => p.1.2) (hh h))
  rw [H.px.finish,show Q.x 1 = p from G.px.finish] at hx'
  rw [H.py.finish,show Q.y 1 = q from G.py.finish] at hy'
  exact ⟨hx'.symm,hy'.symm⟩

lemma Fit.full [CompleteSpace E] (F : Fit D p q δ P A B)
    (H : Best D p q δ (A 1) (B 1) P.x P.y) (hδ : 0 < δ) (hp : independent p q) :
    Unaligned P 1 :=
  fun _ ht => rank_transfer hp (F.fixes H hδ ht)

lemma spin_rate {t k : ℝ} (h : Dynamics D δ k P t) (u z : E) :
    HasDerivAt (spin P u z) 0 t := by
  convert! ((((inner_fixed h.dx u).mul (inner_fixed h.dv z)).add
      ((inner_fixed h.dy u).mul (inner_fixed h.dw z))).sub
      ((inner_fixed h.dv u).mul (inner_fixed h.dx z))).sub
      ((inner_fixed h.dw u).mul (inner_fixed h.dy z)) using 1
  simp only [Form.X,Form.Y,inner_neg_left,inner_add_left,real_inner_smul_left]
  ring

lemma Fit.fan [CompleteSpace E] (F : Fit D p q δ P A B)
    (H : Best D p q δ (A 1) (B 1) P.x P.y) (hδ : 0 < δ) (hp : independent p q) :
    Fan D δ 1 1 P := by
  refine ⟨one_pos,F.dynamics hδ,F.full H hδ hp,?_⟩
  intro t ht u z
  have hc : Continuous (spin P u z) := by
    have hx := F.first.xc
    have hy := F.second.xc
    have hv := F.first.vc
    have hw := F.second.vc
    unfold spin
    fun_prop
  have he : spin P u z 0 = 0 := by simp [spin,H.px.start,H.py.start]
  rw [← he]
  apply tendsto_nhds_unique (tendsto_const_nhds (f := 𝓝[>] (0:ℝ)))
  apply hc.continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  exact const_open (fun r hr => spin_rate (F.dynamics hδ r hr) u z) hs ht

end Variational.Fixed

end ThreeBody
