import PlaneGapFinal

/-! Too many Cartesian polynomial readings satisfy a relation even on a reducible family. -/
namespace Three.PlaneRead
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction _root_.Three.RealPhase.Data.Radial PlaneGap Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {S T : Set Snapshot} {r : Snapshot} {ι : Type} {v : ι → Phase} {f : Phase}


def readings (v : ι → Phase) (r : Snapshot) := observe (relative r) ∘ v

theorem too_many [Fintype ι] (s : S ⊆ m.shell h ℓ) (a : Ordinary v)
    (k : ℕ) (y : 12 ≤ Fintype.card ι + k) (z : ↑k < (cartEquations S).height) :
    Relation (readings v) S := by
  apply Data.Radial.cover
  intro Q q
  have u := cartPiece_sub s Q
  apply (Data.Radial.translate (v:=v) u (fun _ => rfl)).mpr
  intro w
  have p : (cartEquations (cartPiece S Q)).IsPrime := by
    rw [cartPiece_equations s q]
    exact q.1.1
  have b := ordinary_count ((same_prime u).mp p) w a k y
  rw [←cartesian_count (m:=m) (S:=cartPiece S Q) (fun _ j => (u j).1),
    cartPiece_equations s q] at b
  exact z.not_ge ((Ideal.height_mono q.1.2).trans b)

theorem five (s : S ⊆ slice m h ℓ n) (j : n ≠ 0)
    (z : ∀ r ∈ S, f ∈ Trace.ideal m r) (w : f ∉ equationsOf (slice m h ℓ n))
    {v : Fin 5 → Phase} (a : Ordinary v) : Relation (readings v) S := by
  apply too_many (m:=m) (h:=h) (ℓ:=ℓ) (fun _ k => (s k).1) a 7 (by simp)
  exact lt_of_lt_of_le (by norm_num) (PlaneGap.common s j z w)

end
end Three.PlaneRead
