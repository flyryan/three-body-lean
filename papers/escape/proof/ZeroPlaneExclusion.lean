import ZeroPlaneGeneric

/-! A trace of height six cannot belong to the exceptional list, even at a collinear instant. -/
namespace Three.ZeroPlane
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Restriction LevelChart FreeDirections
variable {m : Data} {h : ℝ} {r : Snapshot} {T S : Set Snapshot} {n : V ℝ} {w : Coord}


lemma avoids (k : r ∈ m.shell h 0) (t : (cartEquations (Trace.hull m r)).height = 6) :
    ¬ ∃ S ∈ catalogue m h, r ∈ S := by
  have s := Trace.level k
  have p := Trace.cart_prime k
  have b := Tilt.two_plane s p t.le (Trace.persistent m r) (Tilt.rank s p (Trace.in_plane k))
  rintro ⟨_,⟨P,⟨_,T,f,g⟩,rfl⟩,v⟩
  have y : P ≤ Trace.ideal m r := Symmetry.maximal m.law v.2 g.invariant
  have d : P = Trace.ideal m r := by
    rcases y.eq_or_lt with j|j
    · exact j
    have := g.prime
    have := Trace.prime m r
    have z := (add_le_add_left g.size 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime j)
    rw [cartesian_count (S:=Trace.hull m r) (m:=m) (fun _ e => e.1),Trace.equations k.1] at t
    rw [t] at z
    norm_num at z
  have i : T ⊆ Trace.hull m r := by
    change T ⊆ Thin.family m (Trace.ideal m r)
    rw [←d]
    exact inside f g
  exact (larger f i s).free b

theorem exact_list (k : r ∈ m.shell h 0) (a : area r ≠ 0) :
    (cartEquations (Trace.hull m r)).height = 6 ↔ ¬ ∃ S ∈ catalogue m h, r ∈ S :=
  ⟨avoids k,six k a⟩

end
end Three.ZeroPlane
