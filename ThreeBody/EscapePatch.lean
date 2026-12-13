module

public import ThreeBody.EscapeControl
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # A partial endpoint map cannot raise Hausdorff dimension on a compact part -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

open MeasureTheory

variable {F : E → E} {O K : Set E} {T S R : ℝ} {z w : ℝ → E}
variable {κ : NNReal} {v : ℝ}

def patch (F : E → E) (K : Set E) (R : ℝ) (D : Set (E × ℝ)) : Set E :=
  {y | ∃ (T : ℝ) (z : ℝ → E), T ∈ Icc 0 R ∧ (z 0,T) ∈ D ∧
    FlowPiece F (· ∈ K) T z ∧ z T = y}

/-- No openness of the domain of the partial flow is needed. A choice of
representatives defines the endpoint map on the times that occur. -/
theorem patch_dim_of_bounds (hF : LipschitzOnWith κ F K) (hv : ∀ x ∈ K, ‖F x‖ ≤ v)
    (hv0 : 0 ≤ v) (R : ℝ) (D : Set (E × ℝ)) :
    dimH (patch F K R D) ≤ dimH D := by
  let I := {p : E × ℝ | p ∈ D ∧ p.2 ∈ Icc 0 R ∧
    ∃ z : ℝ → E, z 0 = p.1 ∧ FlowPiece F (· ∈ K) p.2 z}
  have he (p : E × ℝ) (hp : p ∈ I) :
      ∃ z : ℝ → E, z 0 = p.1 ∧ FlowPiece F (· ∈ K) p.2 z := hp.2.2
  choose! γ hγ hγ' using he
  let u (p : E × ℝ) := γ p p.2
  let k : NNReal := ⟨exp (κ*R) + v,add_nonneg (exp_pos _).le hv0⟩
  have hL : LipschitzOnWith k u I := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    have h := compare hF hv hv0 hp.2.1 hq.2.1 (hγ' p hp) (hγ' q hq)
    rw [hγ p hp,hγ q hq,Prod.mk.eta,Prod.mk.eta] at h
    exact h
  have hsub : patch F K R D ⊆ u '' I := by
    rintro _ ⟨T,z,hT,hd,hz,rfl⟩
    let p := (z 0,T)
    have hp : p ∈ I := ⟨hd,hT,z,rfl,hz⟩
    refine ⟨p,hp,?_⟩
    have hh := same_time hF hT.1 (hγ' p hp) hz
    have h₀ : γ p 0 = z 0 := hγ p hp
    rw [h₀,dist_self,zero_mul] at hh
    exact dist_le_zero.mp hh
  exact (dimH_mono hsub).trans (hL.dimH_image_le.trans (dimH_mono fun _ h => h.1))

theorem patch_dim (hk : IsCompact K) (hs : ∀ x ∈ K, ContDiffAt ℝ 1 F x)
    (R : ℝ) (D : Set (E × ℝ)) : dimH (patch F K R D) ≤ dimH D := by
  have hl : LocallyLipschitzOn K F := by
    intro x hx
    obtain ⟨k,s,h,h'⟩ := (hs x hx).exists_lipschitzOnWith
    exact ⟨k,s,mem_nhdsWithin_of_mem_nhds h,h'⟩
  obtain ⟨k,hk'⟩ := hl.exists_lipschitzOnWith_of_compact hk
  obtain ⟨v,hv⟩ := hk.exists_bound_of_continuousOn hk'.continuousOn
  exact patch_dim_of_bounds hk' (fun x hx => (hv x hx).trans (le_max_right 0 v))
    (le_max_left _ _) R D

end ThreeBody.Release.Escape
