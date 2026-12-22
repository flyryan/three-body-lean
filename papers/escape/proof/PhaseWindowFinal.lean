import PhaseWindowSufficient

/-! No optimization over launch positions is needed for a proposed positive energy decrease. -/
namespace Three.PhaseWindow
noncomputable section
open PhasePrice PhaseSpectrum 
variable {a b c d J x y k h A R δ u v : ℝ}

theorem criterion (a : 0<c) (b : 0<d) (j : 0<J) (q : 0<δ) :
    PhaseSpectrum.Attained true c d J h (h-2*δ) ↔ Lower c d J h δ := by
  rw [reciprocal]
  exact ⟨by rintro ⟨_,_,f,u⟩;exact necessary a b j q f u,sufficient a b q⟩

theorem general (a : 0<c) (b : 0<d) (j : 0<J)
    (o : PhaseSpectrum.Attained true c d J h h) :
    PhaseSpectrum.Attained true c d J h k ↔
      k=h ∨ k<h ∧ Lower c d J h ((h-k)/2) := by
  by_cases p:k=h
  · exact iff_of_true (p.symm ▸ o) (.inl p)
  have i:k=h-2*((h-k)/2):=by ring
  have eq (n : k<h) : PhaseSpectrum.Attained true c d J h k ↔ Lower c d J h ((h-k)/2):=by
    have r:=criterion (h:=h) a b j (half_pos (sub_pos.mpr n))
    rwa [←i] at r
  refine ⟨fun u=>?_,?_⟩
  · obtain ⟨x,y,_,f⟩:=reciprocal.mp u
    have z:k<h:=lt_of_le_of_ne (by
      rw [←f,level]
      linarith only [mul_le_mul_of_nonneg_left (le_abs_self x) a.le,
        mul_le_mul_of_nonneg_left (le_abs_self y) b.le]) p
    exact .inr ⟨z,(eq z).mp u⟩
  rintro (z|⟨n,u⟩)
  · exact (p z).elim
  exact (eq n).mpr u

end
end Three.PhaseWindow
