import TriangleFormReal

/-! Nonvanishing of the determinant in the prime quotient only needs one physical triangle. -/
namespace Three.TriangleForm
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {r : Snapshot} {q : Poly ℝ}


theorem two (w : HasPoint m P) : (2:Phase) ∉ P := by
  obtain ⟨z,_,_,k⟩ := w.ex
  intro e
  have y := RingHom.mem_ker.mp (k e)
  rw [map_ofNat] at y
  norm_num at y

theorem depends (p : P.IsPrime) (w : HasPoint m P)
    {A B C U V W d e f : Phase} (n : d ∉ P)
    (j : bend2 d e A B U ∈ P) (k : bend2 d f A C V ∈ P)
    (t : bend2 d (e+f) A (B+C+2*W) (U+V) ∈ P) : disc A B C U V W ∈ P := by
  let _ := p
  let π := Ideal.Quotient.mk P
  have nd : π d ≠ 0 := fun y => n (Ideal.Quotient.eq_zero_iff_mem.mp y)
  have q : (2 : Phase ⧸ P) ≠ 0 := by
    have b : π 2 ≠ 0 := fun y => two w (Ideal.Quotient.eq_zero_iff_mem.mp y)
    rwa [map_ofNat] at b
  have a := Ideal.Quotient.eq_zero_iff_mem.mpr j
  have b := Ideal.Quotient.eq_zero_iff_mem.mpr k
  have c := Ideal.Quotient.eq_zero_iff_mem.mpr t
  have d2 (g h i j k : Phase) :
      π (bend2 g h i j k) = bend2 (π g) (π h) (π i) (π j) (π k) := by
    simp only [bend2,map_add,map_mul,map_sub,map_pow]
  change π _ = 0 at a b c
  rw [d2] at a b c
  simp only [map_add,map_mul,map_ofNat] at c
  have u := singular q nd a b c
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π _ = 0
  simpa only [disc,map_add,map_sub,map_mul,map_ofNat,map_pow] using u

end
end Three.TriangleForm
