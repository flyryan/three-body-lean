module

public import ThreeBody.SpatialCusp

/-! # Mass-dependent gap asymptotics in the original time and frame -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

theorem Flight.impact₁ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).1 = (f t).2.1) :
    Tendsto (fun u => ‖(f u).2.1 - (f u).1‖^3 / (u-t)^2)
      (𝓝[≠] t) (𝓝 (9*(M.G*(M.m₁+M.m₂)/2))) := by
  obtain ⟨z,H⟩ := A.follows
  obtain ⟨s,rfl⟩ := H.lives ht
  have hz : r₁ (z s) = 0 := by
    rw [←(H.run.valid s).equal₁,←H.run.point,H.position ht]
    exact congrArg (fun x => x - M.center (f (clock M e z s))) ha
  apply (H.run.collision₁ hz).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (A.isOpen.mem_nhds ht)] with u hu
  rw [H.position hu]
  simp only [centered,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]

theorem Flight.cusp₁ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).1 = (f t).2.1) :
    ¬DifferentiableAt ℝ (fun s => (f s).1) t ∧
    ¬DifferentiableAt ℝ (fun s => (f s).2.1) t := by
  have G := A.laws t ht
  refine cusp M.h₁ M.h₂ ?_ ha ?_ (A.impact₁ ht ha)
  · exact mul_pos (by norm_num) (div_pos (mul_pos M.grav (add_pos M.h₁ M.h₂)) (by norm_num))
  apply pair_diff (c := M.m₃) G (G.first ha).1
  intro s
  exact mass_center M (f s)

theorem Flight.impact₂ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).2.1 = (f t).2.2) :
    Tendsto (fun u => ‖(f u).2.2 - (f u).2.1‖^3 / (u-t)^2)
      (𝓝[≠] t) (𝓝 (9*(M.G*(M.m₂+M.m₃)/2))) := by
  obtain ⟨z,H⟩ := A.follows
  obtain ⟨s,rfl⟩ := H.lives ht
  have hz : r₂ (z s) = 0 := by
    rw [←(H.run.valid s).equal₂,←H.run.point,H.position ht]
    exact congrArg (fun x => x - M.center (f (clock M e z s))) ha
  apply (H.run.collision₂ hz).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (A.isOpen.mem_nhds ht)] with u hu
  rw [H.position hu]
  simp only [centered,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]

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

theorem Flight.impact₃ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).2.2 = (f t).1) :
    Tendsto (fun u => ‖(f u).1 - (f u).2.2‖^3 / (u-t)^2)
      (𝓝[≠] t) (𝓝 (9*(M.G*(M.m₃+M.m₁)/2))) := by
  obtain ⟨z,H⟩ := A.follows
  obtain ⟨s,rfl⟩ := H.lives ht
  have hz : r₃ (z s) = 0 := by
    rw [←(H.run.valid s).equal₃,←H.run.point,H.position ht]
    exact congrArg (fun x => x - M.center (f (clock M e z s))) ha
  apply (H.run.collision₃ hz).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (A.isOpen.mem_nhds ht)] with u hu
  rw [H.position hu]
  simp only [centered,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]

theorem Flight.cusp₃ (A : Flight M e D f) (ht : t ∈ D) (ha : (f t).2.2 = (f t).1) :
    ¬DifferentiableAt ℝ (fun s => (f s).2.2) t ∧
    ¬DifferentiableAt ℝ (fun s => (f s).1) t := by
  have G := A.laws t ht
  refine cusp M.h₃ M.h₁ ?_ ha ?_ (A.impact₃ ht ha)
  · exact mul_pos (by norm_num) (div_pos (mul_pos M.grav (add_pos M.h₃ M.h₁)) (by norm_num))
  apply pair_diff (c := M.m₂) G (G.last ha).1
  intro s
  rw [mass_center]
  abel

end ThreeBody.Space
