import ExitBoundaryLimit

/-! A nonzero collapsing coordinate adds a further independent reading. -/
namespace Three.ExitBoundary
noncomputable section
open Filter Topology MvPolynomial 
variable {ι : Type} {A : ℝ→ℝ→ℝ} {W : ℝ→ℝ→ι→ℝ} {Z : ℝ→ι→ℝ}


lemma first (a : approaches A W Z) (z : independent Z)
    (f : Polynomial (MvPolynomial ι ℝ)) (h : vanishes A W f) :
    f.coeff 0=0 := by
  apply z
  filter_upwards [a,h] with s j u
  have k:=limit j.1 j.2.2 f
  rw [Polynomial.eval₂_at_zero] at k
  exact tendsto_nhds_unique_of_eventuallyEq k tendsto_const_nhds u

theorem cancel (a : approaches A W Z) (z : independent Z)
    (f : Polynomial (MvPolynomial ι ℝ)) (h : vanishes A W f) :
    f=0 := by
  by_contra no
  induction e : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind k ih =>
    obtain ⟨p,j⟩:= Polynomial.X_dvd_iff.mpr (first a z f h)
    have n : p≠0:=fun l=>no (by rw [j,l,mul_zero])
    have b : vanishes A W p := by
      filter_upwards [h,a] with s w l
      filter_upwards [w,l.2.1] with t y g
      rw [j,Polynomial.eval₂_mul,Polynomial.eval₂_X] at y
      exact (mul_eq_zero.mp y).resolve_left g
    rw [j,Polynomial.natDegree_X_mul n] at e
    exact ih _ ((Nat.lt_succ_self _).trans_eq e) p b n rfl

theorem raise (a : approaches A W Z) (z : independent Z) :
    full (fun s t=>Three.Radial.cons (A s t) (W s t)) := by
  intro f e
  apply (optionEquivLeft ℝ ι).injective
  rw [map_zero]
  apply cancel a z
  filter_upwards [e] with s h
  filter_upwards [h] with t w
  exact (Three.Radial.encode (RingHom.id ℝ) (W s t) (A s t) f).symm.trans w

theorem clock [Fintype ι] (p : ExitAlong.free Z) :
    independent (fun s=>Three.Radial.cons s (Z s)) := by
  intro f a
  exact p f a

end
end Three.ExitBoundary
