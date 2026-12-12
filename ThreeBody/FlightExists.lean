module

public import ThreeBody.RegularFinish
public import ThreeBody.DirectPair

/-! # Existence of a direct Newtonian arc at every positive duration -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}


open Variational
variable {p q : E}

lemma Euler.V_nonnegative (D : Euler ι) (p q : E) : 0 ≤ D.V p q :=
  Finset.sum_nonneg (fun i _ => div_nonneg (D.pos i).le (norm_nonneg _))

lemma Variational.independent.regular (hp : independent p q) (D : Euler ι) : D.Regular p q :=
  regular_rank (P := liftPath (fun _ => p) (fun _ => q)) (t := 1) hp

lemma Variational.independent.scale (hp : independent p q) {s : ℝ} (hs : 0 < s) :
    independent (s • p) (s • q) := by
  unfold independent at *
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,real_inner_smul_right]
  convert! mul_pos (show 0 < s^4 by positivity) hp using 1
  ring

namespace Flight
variable {δ : ℕ → ℝ} {Z : ℕ → Path E} {M : ℝ}

/-- Compactness at a full-rank endpoint. Retain the interior velocity limits
as well as the limiting Newtonian flight. -/
theorem select [ProperSpace E]
    (H : ∀ n, Fan D (δ n) 1 1 (Z n)) (B : ∀ n, BoundedArc M (Z n)) (hm : 0 < M)
    (hd : ∀ n, 0 ≤ δ n) (hd' : Tendsto δ atTop (𝓝 0))
    (hx : Tendsto (fun n => (Z n).x 1) atTop (𝓝 p))
    (hy : Tendsto (fun n => (Z n).y 1) atTop (𝓝 q))
    (hp : independent p q) :
    ∃ P : Path E, Flight D 1 P ∧ P.x 1 = p ∧ P.y 1 = q ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Convergence D 1 P (Z ∘ φ) := by
  obtain ⟨φ,hφ,_,_,X,Y,_,hX,hY⟩ :=
    select_curves (τ := fun _ => 1) (R := 1) B hm (fun _ => right)
  have hx0 := hX.start (fun n => (B (φ n)).x0)
  have hy0 := hY.start (fun n => (B (φ n)).y0)
  have he := tendsto_nhds_unique (hX.point _ right) (hx.comp hφ.tendsto_atTop)
  have hf := tendsto_nhds_unique (hY.point _ right) (hy.comp hφ.tendsto_atTop)
  have hc := newton_limit (Q := Z ∘ φ) (d' := δ ∘ φ) (l' := fun _ => 1)
    (fun n => H (φ n)) (fun n => hd (φ n)) hm.le
    (fun n => (B (φ n)).mx) (fun n => (B (φ n)).my) hX.point hY.point hX.joint hY.joint
    (hd'.comp hφ.tendsto_atTop) tendsto_const_nhds one_pos
  have hr : 0 < (liftPath X Y).detGram 1 := by
    change independent (X 1) (Y 1)
    rwa [he,hf]
  obtain ⟨a,b,ha⟩ := regular_finish (P := liftPath X Y) hx0 hy0 hX.cont.continuousOn
    hY.cont.continuousOn hr hc.flow hc.spread
  refine ⟨_,ha,he,hf,φ,hφ,⟨one_pos,ha.flow,hc.spread,ha.fan.still,hc.x,hc.y,?_,?_⟩⟩
  · intro t ht; simpa only [finishVelocity,ht.2,ite_true] using hc.v t ht
  intro t ht; simpa only [finishVelocity,ht.2,ite_true] using hc.w t ht

theorem exists_unit [ProperSpace E] (D : Euler ι) (hp : independent p q) :
    ∃ P : Path E, Flight D 1 P ∧ P.x 1 = p ∧ P.y 1 = q := by
  obtain ⟨d,_,hd,hd'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose Z H B hx hy using fun n => Fixed.soft_bounded D hp (hd n)
  have hm := mul_pos (show (0:ℝ)<2 by norm_num) (add_pos_of_pos_of_nonneg hp.size
    (D.V_nonnegative p q))
  have h1 : Tendsto (fun n => (Z n).x 1) atTop (𝓝 p) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hx n).symm)
  have h2 : Tendsto (fun n => (Z n).y 1) atTop (𝓝 q) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hy n).symm)
  obtain ⟨P,F,hx',hy',_⟩ := select H B hm (fun n => (hd n).le) hd' h1 h2 hp
  exact ⟨P,F,hx',hy'⟩

theorem exists_at [ProperSpace E] (D : Euler ι) (hp : independent p q) (ht : 0 < T) :
    ∃ P : Path E, Flight D T P ∧ P.x T = p ∧ P.y T = q := by
  obtain ⟨u,hu,he⟩ := clock_root ht one_pos
  obtain ⟨P,F,hx,hy⟩ := exists_unit D (hp.scale (show 0 < (u^2)⁻¹ by positivity))
  obtain ⟨G,h1,h2,_⟩ := F.longer hu he
  exact ⟨_,G,by rw [h1,hx,smul_inv_smul₀ (by positivity)],
    by rw [h2,hy,smul_inv_smul₀ (by positivity)]⟩

end Flight

/-- Incoming relative velocity columns at the starting triangle, with a
fixed amount of physical time left before total collision. -/
def DirectLaunch (D : Euler ι) (p q : E) (T : ℝ) (v : E × E) : Prop :=
  ∃ P : Path E, Flight D T P ∧ P.x T = p ∧ P.y T = q ∧ v = (-P.v T,-P.w T)

/-- No restriction on energy. Existence and uniqueness of the launch are
proved independently, so uniqueness also covers non-minimizing candidates. -/
theorem direct_time [ProperSpace E] (D : Euler ι) (hp : independent p q) (ht : 0 < T) :
    ∃! v : E × E, DirectLaunch D p q T v := by
  obtain ⟨P,H,hx,hy⟩ := Flight.exists_at D hp ht
  refine ⟨_,⟨P,H,hx,hy,rfl⟩,?_⟩
  rintro v ⟨Q,G,hx',hy',rfl⟩
  obtain ⟨ha,hb⟩ := H.velocity_unique G (hx'.trans hx.symm) (hy'.trans hy.symm)
  rw [ha,hb]

end ThreeBody
