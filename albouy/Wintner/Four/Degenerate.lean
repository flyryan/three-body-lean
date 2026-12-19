module

public import Four.Affine
public import Tilt.Line

/-! A moving configuration of distinct bodies cannot stay collinear.
The normal to a chosen edge and its derivative works simultaneously
for every other body, even when the two vectors are parallel. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt Set Filter Topology
open scoped Matrix

section
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ}
    {u : ℝ} {i j : ι}

theorem Physical.line (s : Physical m I q v) (hu : u ∈ I) (ij : i ≠ j)
    (h : ∀ᶠ t in 𝓝 u, ¬ Wide (q t)) : Plane I q := by
  have d (k) := hasDerivAt_pi.mp (s.first _ hu) k
  have nx := sub_ne_zero.mpr (s.apart u hu j i ij.symm)
  obtain ⟨n,nn,xn,an⟩ := normal_two nx (v u j-v u i)
  have g (k : ι) : n ⬝ᵥ (q u k-q u i) = 0 ∧ n ⬝ᵥ (v u k-v u i) = 0 := by
    have z : ∀ᶠ t in 𝓝 u, (q t j-q t i) ⨯₃ (q t k-q t i) = 0 :=
      h.mono fun _ t => by_contra fun r => t ⟨i,j,k,r⟩
    have e := (cross_deriv ((d j).sub (d i)) ((d k).sub (d i))).unique
      ((hasDerivAt_const u (0:V ℝ)).congr_of_eventuallyEq z)
    obtain ⟨c,r⟩ := parallel nx z.self_of_nhds
    have g : (q u j-q u i) ⨯₃ ((v u k-v u i) - c • (v u j-v u i)) = 0 := by
      rw [map_sub,map_smul]
      change (v u j-v u i) ⨯₃ (q u k-q u i) +
        (q u j-q u i) ⨯₃ (v u k-v u i) = 0 at e
      rw [r,map_smul,← cross_anticomm (q u j-q u i) (v u j-v u i),smul_neg,
        neg_add_eq_sub] at e
      exact e
    obtain ⟨a,b⟩ := parallel nx g
    rw [dotProduct_comm,dotProduct_comm n,r,sub_eq_iff_eq_add.mp b,add_dotProduct,
      smul_dotProduct,smul_dotProduct,smul_dotProduct,xn,an,smul_zero,smul_zero,add_zero]
    exact ⟨rfl,rfl⟩
  exact s.plane hu nn (fun k => (g k).1) (fun k => (g k).2)

theorem Physical.regular_somewhere (s : Physical m I q v) (hu : u ∈ I) (ij : i ≠ j)
    (np : ¬ Plane I q) : ∃ t∈I, Wide (q t) := by
  by_contra h
  exact np (s.line hu ij ((s.open_time.eventually_mem hu).mono fun t ht w => h ⟨t,ht,w⟩))

end

theorem Physical.drift_affine_iff {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
    (s : Physical m I q v) (np : ¬ Plane I q) : Affine I q ↔ Parallelogram m I q v := by
  have hi : I.Nonempty := by
    by_contra h
    exact np ⟨![1,0,0],fun e => one_ne_zero (congrFun e 0),
       fun t ht => (h ⟨t,ht⟩).elim⟩
  obtain ⟨u,hu⟩ := hi
  obtain ⟨t,ht,w⟩ := s.regular_somewhere hu (show (0:Label) ≠ 1 by decide) np
  exact s.affine_iff ht w np

end Four
