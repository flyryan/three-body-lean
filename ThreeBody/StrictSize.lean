module

public import ThreeBody.KeplerEquality

/-! # Strict exclusion at the boundary of a comparison window -/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody
open Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {C : Arc} {q v : ℝ → Bodies E} {T u H : ℝ}

namespace Sundman.Total
variable (A : Total M T q v)
include A

/-- Contact with the reference radius forces the actual starting
energy and both radial data. Earlier binary events are allowed. -/
theorem contact (hc : C.k = kappa M) (he : C.e ≤ M.energyOf (q 0) (v 0))
    (hu : u ∈ Ioo 0 (2*π)) (ht : C.elapsed u = T)
    (hi : M.spread (q 0) ≤ C.radius u ^ 2) :
    M.energyOf (q 0) (v 0) = C.e ∧ M.inward (q 0) (v 0) = C.radius u*C.velocity u ∧
      Uniform.equilateral (q 0) ∧ Radial (q 0) (v 0) (rate M (q 0) (v 0)) := by
  have hs := le_antisymm hi (A.at_angle hc he hu ht).1
  obtain ⟨W,hw,G⟩ := A.scalar
  obtain ⟨h₁,h₂⟩ := Arc.equality G he (A.potential_input hc) hu ht hs
  rw [hw] at h₂
  change M.inward (q 0) (v 0) = _ at h₂
  exact ⟨h₁.symm,h₂,A.deadline_rigid hc h₁ (by rw [hs,h₂,C.reading_exact hu,ht])⟩

theorem strict_size (hc : C.k = kappa M) (he : C.e ≤ M.energyOf (q 0) (v 0))
    (hu : u ∈ Ioo 0 (2*π)) (ht : C.elapsed u = T) (hn : ¬Uniform.equilateral (q 0)) :
    C.radius u ^ 2 < M.spread (q 0) :=
  lt_of_not_ge fun hi => hn (A.contact hc he hu ht hi).2.2.1

theorem strict_interval (hc : C.k = kappa M) (he : C.e ≤ M.energyOf (q 0) (v 0))
    (hu : u ∈ Ioo 0 π) (hi : M.spread (q 0) ≤ C.radius u ^ 2)
    (hn : ¬Uniform.equilateral (q 0)) :
    T < C.elapsed u ∨ C.period - C.elapsed u < T := by
  have hu' : u ∈ Ioo 0 (2*π) := ⟨hu.1,by linarith only [hu.2,pi_pos]⟩
  have hu'' : 2*π-u ∈ Ioo 0 (2*π) :=
    ⟨sub_pos.mpr hu'.2,sub_lt_self _ hu.1⟩
  rcases A.excluded_interval hc he hu hi with h|h
  · exact Or.inl (h.lt_of_ne fun hh => hi.not_gt (A.strict_size hc he hu' hh.symm hn))
  apply Or.inr
  apply h.lt_of_ne
  intro hh
  rw [← C.other_time] at hh
  have hg := A.strict_size hc he hu'' hh hn
  rw [C.other_radius] at hg
  exact hi.not_gt hg

end Sundman.Total

namespace Placement
variable [ProperSpace E] (M : Masses) (x : Placement E)

/-- Whenever the reference reaches the prescribed size, a nonequilateral
direct trip of exactly that duration has strictly lower energy. -/
theorem lower_at_contact (hn : ¬Uniform.equilateral x.val)
    (hc : C.k = kappa M) (hu : u ∈ Ioo 0 (2*π))
    (hi : M.spread x.val ≤ C.radius u^2) :
    energy M x (C.elapsed u) < C.e := by
  obtain ⟨V,A,_⟩ := physical_time M x.property 0 (C.elapsed_pos hu.1)
  rw [at_time M A]
  obtain ⟨_,q,v,G,hq,hv⟩ := A
  by_contra! he
  rw [← hq,← hv] at he
  rw [← hq] at hn hi
  exact hi.not_gt ((of_fall G).strict_size hc he hu rfl hn)

theorem strict_upper (hn : ¬Uniform.equilateral x.val) :
    leastEnergy M x < -(kappa M/√(M.spread x.val)) := by
  have hp := sqrt_pos.mpr (size_pos M x)
  have hh := div_pos (kappa_pos M) hp
  let C := Arc.reference M hh
  have hr : C.radius π = √(M.spread x.val) := by
    rw [Arc.ref_peak]
    have := kappa_pos M
    field_simp
  have hi : M.spread x.val ≤ C.radius π^2 := by rw [hr,sq_sqrt (size_pos M x).le]
  have hu := lower_at_contact M x hn (Arc.ref_k M hh)
    (show π ∈ Ioo 0 (2*π) by constructor <;> linarith only [pi_pos]) hi
  exact ((minimizes M x).2.2 _ (C.elapsed_pos pi_pos)).trans_lt
    (hu.trans_eq (Arc.ref_energy M hh))

theorem strict_range (hn : ¬Uniform.equilateral x.val) :
    leastEnergy M x ∈ Ioo (-M.binding x.val) (-(kappa M/√(M.spread x.val))) :=
  ⟨strict_lower M x hn,strict_upper M x hn⟩

/-- The upper endpoint of the universal size window also has at least
two solutions for every nonequilateral placement. -/
theorem two_at_peak (hn : ¬Uniform.equilateral x.val) (b : E) :
    ∃ s u V W, s < u ∧ V ≠ W ∧ Collapse M x.val b s V ∧ Collapse M x.val b u W ∧
      M.energyOf x.val V = -(kappa M/√(M.spread x.val)) ∧
      M.energyOf x.val W = -(kappa M/√(M.spread x.val)) := by
  obtain ⟨s,u,V,W,hs,hu,hh⟩ := two_launches M x b
    ⟨strict_upper M x hn,neg_neg_of_pos (div_pos (kappa_pos M) (sqrt_pos.mpr (size_pos M x)))⟩
  exact ⟨s,u,V,W,hs.trans hu,hh⟩

end Placement
end ThreeBody
