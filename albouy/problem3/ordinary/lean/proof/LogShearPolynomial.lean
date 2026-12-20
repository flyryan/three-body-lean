import SevenFinal
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Polynomial

/-! A homogeneous Taylor coefficient tested at an affine slope is a polynomial. -/
namespace Three.LogShear
noncomputable section
open Filter Topology Asymptotics
variable {n : ℕ} {t u : ℝ} {f : ℝ × ℝ → ℝ} {p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ}


open Polynomial

lemma zero_polynomial (q : ℝ[X]) (h : Tendsto (fun t : ℝ => q.eval t) atTop (𝓝 0)) :
    q=0 := by
  by_cases k : 0<q.degree
  · have a : Tendsto (fun t : ℝ => ‖t‖) atTop atTop :=
      tendsto_atTop_mono (fun t => le_abs_self _) tendsto_id
    have b := q.tendsto_norm_atTop k (z:=id) a
    exact ((not_tendsto_nhds_of_tendsto_atTop b _) h.norm).elim
  have e := eq_C_of_degree_le_zero (not_lt.mp k)
  rw [e] at h ⊢
  simp only [eval_C] at h
  have q' : q.coeff 0=0 := tendsto_nhds_unique tendsto_const_nhds h
  rw [q',map_zero]

def slope (t : ℝ) : ℝ × ℝ := (1,t)
def sample (t s : ℝ) : ℝ × ℝ := Real.exp (-t) • slope (t+s)

lemma diagonal (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) (n : ℕ) :
    ∃ q : ℝ[X], ∀ t, p n (fun _ => slope t)=q.eval t := by
  let a : Fin n → ℝ × ℝ := fun _ => (0,1)
  let b : Fin n → ℝ × ℝ := fun _ => (1,0)
  let c (s : Finset (Fin n)) : Fin n → ℝ × ℝ := s.piecewise a b
  let d (s : Finset (Fin n)) : Fin n → ℝ[X] := s.piecewise (fun _ => X) (fun _ => 1)
  refine ⟨∑ s : Finset (Fin n), (∏ i, d s i)*C (p n (c s)), fun t => ?_⟩
  have w : (fun _ : Fin n => slope t)=t • a + b := by
    funext i
    simp [a,b,slope,Prod.smul_mk]
  have v : p n (t • a+b) = ∑ s : Finset (Fin n), p n (s.piecewise (t • a) b) :=
    (p n).toMultilinearMap.map_add_univ (t • a) b
  rw [w,v,eval_finsetSum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [eval_mul,eval_prod,eval_C]
  have y : s.piecewise (t • a) b=(fun i => (d s i).eval t • c s i) := by
    funext i
    by_cases h : i∈s <;> simp [c,d,h]
  rw [y,(p n).map_smul_univ]
  rfl

end
end Three.LogShear
