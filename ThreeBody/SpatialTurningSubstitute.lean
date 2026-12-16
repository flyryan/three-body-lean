module

public import ThreeBody.SpatialTurningLimits

/-! # Changing the projection direction without increasing total degree -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {f u : ℝ[X][X]} {m : ℕ}

lemma Grade.sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X][X]) (h : ∀ i ∈ s, Grade (p i) m) :
    Grade (∑ i ∈ s, p i) m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro i hi
    exact (hi (coeff_zero i)).elim
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have ha := h i (Finset.mem_insert_self i s)
    have hb := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa using ha.add hb

/-- Substitute `u` for the first variable and keep the second variable. -/
def replaceFirst (u : ℝ[X][X]) : ℝ[X][X] →+* ℝ[X][X] :=
  eval₂RingHom (eval₂RingHom (C.comp C) u) X

lemma Grade.linear (hu : Grade u 1) (p : ℝ[X]) :
    Grade (eval₂RingHom (C.comp C) u p) p.natDegree := by
  conv => lhs; rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  apply Grade.sum
  intro i hi
  rw [map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C, RingHom.comp_apply]
  apply ((scalar _).mul (hu.pow i)).le
  simpa using le_natDegree_of_ne_zero (mem_support_iff.mp hi)

lemma Grade.replace (hf : Grade f m) (hu : Grade u 1) :
    Grade (replaceFirst u f) m := by
  rw [f.as_sum_support_C_mul_X_pow, map_sum]
  apply Grade.sum
  intro i hi
  rw [map_mul, map_pow, replaceFirst, coe_eval₂RingHom, eval₂_X, eval₂_C]
  apply ((hu.linear _).mul (X_right.pow i)).le
  simpa using hf i (mem_support_iff.mp hi)

def atPair (x y : ℝ) : ℝ[X][X] →+* ℝ :=
  (evalRingHom y).comp (mapRingHom (evalRingHom x))

lemma atPair_apply (x y : ℝ) (p : ℝ[X][X]) :
    atPair x y p = (atParam p x).eval y := rfl

lemma substitute (u f : ℝ[X][X]) (x y : ℝ) :
    (atParam (replaceFirst u f) x).eval y = (atParam f ((atParam u x).eval y)).eval y := by
  suffices (atPair x y).comp (replaceFirst u) = atPair (atPair x y u) y from
    DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext
  · intro p
    suffices (atPair x y).comp (eval₂RingHom (C.comp C) u) =
        evalRingHom (atPair x y u) by
      simpa [replaceFirst, atPair] using DFunLike.congr_fun this p
    apply Polynomial.ringHom_ext
    · intro r
      simp [atPair]
    simp [atPair]
  simp [replaceFirst,atPair]

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact
