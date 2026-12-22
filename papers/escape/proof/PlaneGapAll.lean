import PlaneGapSlice

/-! The height gap works for every plane, at zero or nonzero angular momentum. -/
namespace Three.PlaneGap
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {P : Ideal CartesianRing}


variable {n : V ℝ}

lemma zero_low (s : S ⊆ Curve.flat m h n) (j : n ≠ 0) (u : m.Persists S)
    (c : m.algebraicOnEnergy h S) (p : (cartEquations S).IsPrime)
    (d : (cartEquations S).height < 8) : S = Curve.flat m h n := by
  have a : S ⊆ m.shell h 0 := fun _ k => (s k).1
  have b : onePlane S := ⟨n,j,fun _ k => (s k).2⟩
  obtain t|t := fixed_gap a p u b
  · obtain ⟨z,y,v⟩ := six_triangle a p t.le u
    have w := le_antisymm (Tilt.at_most_two a p t.le u) (Tilt.rank a p b)
    have g := (SpanSpace.classify a p c).mp ⟨u,by rw [t,w];norm_num⟩
    obtain ⟨e,x⟩ := Restriction.parallel j (s y).2
    refine Set.Subset.antisymm s ?_
    intro q k
    refine g _ y _ k.1 (SpanSpace.reduce v ?_)
    rw [x]
    exact SpanSpace.scaled k.2 e
  exact (d.not_ge t).elim

theorem strict (s : S ⊂ slice m h ℓ n) (j : n ≠ 0)
    (u : m.Persists S) (c : m.algebraicOnEnergy h S) :
    8 ≤ (cartEquations S).height := by
  obtain ⟨r,k,_⟩ := Set.exists_of_ssubset s
  have a := compatible.of_point j k
  by_cases l : ℓ = 0
  · subst ℓ
    have b : S ⊆ m.shell h 0 := fun _ e => (s.1 e).1
    by_contra! t
    obtain ⟨P,q,d⟩ := low t
    have z := cartPiece_equations b q
    have i := zero_low (S:=cartPiece S P) (m:=m) (h:=h) (fun _ v => s.1 v.1) j
      ((persists_pieces b c).mp u _ q) (piece_closed b c q)
      (by rw [z];exact q.1.1) (by rw [z];exact d)
    apply s.2
    change Curve.flat m h n ⊆ S
    rw [←i]
    exact fun _ e => e.1
  rw [spinning m h a l] at s
  exact (gap s.1 l u c).resolve_left (fun e => s.2 e.ge)

end
end Three.PlaneGap
