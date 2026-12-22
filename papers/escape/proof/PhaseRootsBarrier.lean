import PhaseRootsSigns

/-! No real collision tuples satisfy the polynomial test at nonzero angular momentum. -/
namespace Three.PhaseRoots
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ} {k a d g u₀ v₀ : ℝ}

lemma along_axis (l : ℓ≠0) (d : PhaseAltitude.Direction ℓ e) (a : x ×₃ ℓ=0) :
    x=(e ⋆₃ x) • e := by
  have q : e ×₃ x=0:=by
    obtain ⟨k,f⟩:=PhaseExclusion.multiple l a
    rw [f,cross_scaled,d.2,smul_zero]
  obtain ⟨k,g⟩:=Symmetry.Gram.Coordinates.proportional q (d.1.trans_ne one_ne_zero)
  rw [g,dot_mul,d.1,mul_one]

theorem base_ne (l : ℓ≠0) (z : Test m h ℓ t j e r) : B t r.1.pair≠0 := by
  have f:=z.1.nonzero l
  cases j
  · intro b
    change Axial.H t r.1.pair≠0 at f
    have o:=Umbilic.pos f
    have c:=core_pos m t
    have y : signed (core m t) (flank m t) (speed m t false r-h) (orientedLength t e r)
      (sumSquare t r)=0:=z.2
    rw [signed,sumSquare,baseSquare,orientedLength,b,zero_dot,dot_zero,zero_add,mul_zero,
      zero_sub,neg_sq,zero_pow (by decide : 2≠0),mul_zero,sub_zero] at y
    exact (mul_pos (pow_pos c 2) o).ne' y
  exact f

theorem ordinary_shape (l : ℓ≠0) (a : Test m h ℓ t j e r) : r.1.apart :=
  (Triple.admissible _).mp (PhasePotential.apart (base_ne l a) (perp l a.1.1.1))

lemma square (l : ℓ≠0) (d : PhaseAltitude.Direction ℓ e) (z : Aligned t false ℓ r.1.pair) :
    baseSquare t r=(orientedLength t e r)^2 := by
  have u : B t r.1.pair=orientedLength t e r • e:=along_axis l d z.1
  rw [baseSquare,u,mul_dot,dot_mul,d.1,mul_one,pow_two]

end
end Three.PhaseRoots
