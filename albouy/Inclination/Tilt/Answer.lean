module

public import Tilt.Angle
public import Tilt.Line

/-! A physical statement of the constant-inclination classification in
Albouy, Cabral and Santos, Problem 3, example 3. No restriction on energy,
nonresonance, analyticity or distinct masses. -/
@[expose] public section
noncomputable section
namespace Tilt
open Set
open scoped Matrix Real

theorem System.acceleration_formula (M : System) (x : Q ℝ) (i : Idx) :
    M.accel x i = ∑ j ∈ Finset.univ.erase i,
      (M.m j * (M.G / (√((x i-x j) ⬝ᵥ (x i-x j)))^3)) • (x j - x i) := by
  rw [System.accel,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [sub_self,smul_zero,add_zero,System.interaction,System.mass,System.grav,
    len,root_real]
  rfl

/-- With no angle available at any time the first, planar alternative
still holds. When it is available, Physical.angle quantifies both cases. -/
theorem constant_inclination (M : System) (I : Set ℝ) (q v : ℝ → Q ℝ) (θ : ℝ)
    (op : IsOpen I) (con : IsPreconnected I) (has_time : I.Nonempty)
    (apart : ∀ t ∈ I, Apart (q t))
    (first : ∀ t ∈ I, HasDerivAt q (v t) t)
    (second : ∀ t ∈ I, HasDerivAt v (M.accel (q t)) t)
    (fixed : ∀ t ∈ I, M.angular (q t) (v t) ≠ 0 → plane (q t) ≠ 0 →
      tilt (M.angular (q t) (v t)) (plane (q t)) = θ) :
    (∃ n, n ≠ 0 ∧ Flat M I q v n) ∨
    (θ = π / 2 ∧ ∃ L, L ≠ 0 ∧ (∀ t ∈ I, M.angular (q t) (v t) = L) ∧
      Isosceles M I q v L) := by
  have p : Physical M I q v := ⟨op,con,apart,first,second⟩
  by_cases e : ∃ t ∈ I, M.angular (q t) (v t) ≠ 0 ∧ plane (q t) ≠ 0
  · obtain ⟨t,h,l,n⟩ := e
    have g (s) (hs : s ∈ I) : M.angular (q s) (v s) ≠ 0 := by rw [p.conserved h hs]; exact l
    rcases p.angle h l n (θ:=θ) (fun s hs => fixed s hs (g s hs)) with ⟨_,a⟩|⟨r,c⟩
    · exact Or.inl ⟨_,l,a⟩
    · exact Or.inr ⟨r,_,l,fun _ hs => p.conserved h hs,c⟩
  left
  apply p.degenerate has_time
  intro t h
  by_cases l : M.angular (q t) (v t) = 0
  · exact Or.inl l
  exact Or.inr (by_contra fun n => e ⟨t,h,l,n⟩)

end Tilt
