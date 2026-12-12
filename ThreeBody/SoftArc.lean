module

public import ThreeBody.Mirror

/-! # An independent terminal pair forces full rank on the open smoothed arc -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A B : ℝ → ℝ} {δ T K L : ℝ} {p q : E} {P : Path E}

lemma Fit.reflect (F : Fit p q δ T P A B) (H : Best p q δ T (A 1) (B 1) P.x P.y)
    {c : ℝ} (hc : c ∈ inside) {R : E ≃ₗᵢ[ℝ] E}
    (hx : R (P.x c) = P.x c) (hy : R (P.y c) = P.y c) :
    Best p q δ T (A 1) (B 1) (mirror R c P.x) (mirror R c P.y) := by
  refine ⟨H.time,F.first.mirror_kinetic hc hx,F.second.mirror_kinetic hc hy,
    mirror_cont H.xc hx,mirror_cont H.yc hy,?_⟩
  intro S K L x y hs h g
  rw [cost,potential_mirror]
  exact H.least S K L x y hs h g

lemma Fit.fixes [CompleteSpace E] (F : Fit p q δ T P A B)
    (H : Best p q δ T (A 1) (B 1) P.x P.y) (hδ : 0 < δ) {c : ℝ} (hc : c ∈ inside)
    (R : E ≃ₗᵢ[ℝ] E) (hx : R (P.x c) = P.x c) (hy : R (P.y c) = P.y c) :
    R p = p ∧ R q = q := by
  have G := F.reflect H hc hx hy
  obtain ⟨v,w,A',B',F',_,_⟩ := G.solve hδ
  let Q : Path E := ⟨mirror R c P.x,mirror R c P.y,v,w⟩
  have hQ (t : ℝ) (ht : t ∈ inside) : Dynamics equal δ (T^2) Q t := F'.dynamics hδ t ht
  have hP (t : ℝ) (ht : t ∈ inside) : Dynamics equal δ (T^2) (rotate R P) t :=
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
  have hh := unique_phase hs' (v := equal.field δ (T^2))
    (fun _ h => equal.vector_smooth _ (hQ _ h).safe)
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

lemma Fit.full [CompleteSpace E] (F : Fit p q δ T P A B)
    (H : Best p q δ T (A 1) (B 1) P.x P.y) (hδ : 0 < δ) (hp : independent p q) :
    Unaligned P 1 :=
  fun _ ht => rank_transfer hp (F.fixes H hδ ht)

/-- Physical time has been changed to t in [0,1]. T is the physical duration. -/
structure Track (δ T : ℝ) (P : Path E) : Prop where
  time : 0 < T
  x0 : P.x 0 = 0
  y0 : P.y 0 = 0
  xc : ContinuousOn P.x unit
  yc : ContinuousOn P.y unit
  flow : ∀ t ∈ inside, Dynamics equal δ (T^2) P t
  zero : ∀ t ∈ inside, P.energy2 t = 2*(T^2 * equal.soft δ (P.x t) (P.y t))
  free : Unaligned P 1
  still : ∀ t ∈ inside, ∀ u z, spin P u z t = 0

lemma spin_rate {t k : ℝ} (h : Dynamics equal δ k P t) (u z : E) :
    HasDerivAt (spin P u z) 0 t := by
  convert! ((((inner_fixed h.dx u).mul (inner_fixed h.dv z)).add
      ((inner_fixed h.dy u).mul (inner_fixed h.dw z))).sub
      ((inner_fixed h.dv u).mul (inner_fixed h.dx z))).sub
      ((inner_fixed h.dw u).mul (inner_fixed h.dy z)) using 1
  simp only [Form.X,Form.Y,inner_neg_left,inner_add_left,real_inner_smul_left]
  ring

lemma Fit.track [CompleteSpace E] (F : Fit p q δ T P A B)
    (H : Best p q δ T (A 1) (B 1) P.x P.y) (hδ : 0 < δ) (hp : independent p q) :
    Track δ T P := by
  refine ⟨H.time,H.px.start,H.py.start,H.px.cont,H.py.cont,F.dynamics hδ,
    F.point_energy hδ H.free_time,F.full H hδ hp,?_⟩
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

theorem soft_arc [ProperSpace E] (hδ : 0 < δ) (hp : independent p q) :
    ∃ T P, Track δ T P ∧ P.x 1 = p ∧ P.y 1 = q := by
  obtain ⟨T,K,L,x,y,H⟩ := exists_best hδ hp.size
  obtain ⟨v,w,A,B,F,ha,hb⟩ := H.solve hδ
  subst K L
  exact ⟨_,_,F.track H hδ hp,H.px.finish,H.py.finish⟩

end Variational

end ThreeBody
