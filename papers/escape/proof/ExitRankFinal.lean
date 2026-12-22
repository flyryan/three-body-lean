import ExitRankMotion

/-! A third direction transverse to dilation and free time. -/
namespace Three.ExitRank
noncomputable section
open RealPhase ZPlane LogPole LinePole ExitPulse ExitForce ExitRate ExitPlane ExitLift
variable {E : Type} [Field E] [CharZero E] {s x y z : E} {D W : E → E} {k : ℝ →+* E}
  {r P Q : Edge → E} {a b c u w : Edge → ℝ} {F G : Edge → Edge → ℝ}


omit [CharZero E] in
lemma double (h : Clock k D s) (q : rigid D s (D x)) :
    rigid D s (D (2*x)) :=
  rigid.scale h.law (LineField.number h.law 2) q

theorem span (h : Clock k D s) (a b c : Edge→ℝ) (P Q : Edge→E)
    (u : ∀ f,rigid D s (D (ExitLift.read k f P)))
    (v : ∀ f,rigid D s (D (ExitLift.read k f Q)))
    (p : ¬rigid D s (ExitLift.read k (blade a b) P)) :
    ∃ W, variation D s W ∧
      vol (tangent k s a b) (curve k s a b c) (W ∘ impact s P Q)≠0 := by
  by_contra! z
  apply p
  refine ExitRate.leading (b:=2*ExitLift.read k (blade a c) P+ExitLift.read k (blade a b) Q)
    (c:=ExitLift.read k (blade b c) P+2*ExitLift.read k (blade a c) Q)
    h.law h.step (u _) ?_ ?_ (v (blade b c)) ?_
  · rw [h.law.add]
    exact (double h (u (blade a c))).add (v (blade a b))
  · rw [h.law.add]
    exact (u (blade b c)).add (double h (v (blade a c)))
  rw [←cubic]
  intro T ht
  rw [vary h _ _ _ _ ht]
  exact z T ht

theorem rank {v : Point} {m : Data} {δ g : ℝ}
    (h : Clock k D s) (l : Scalene v) (d : δ≠0) (n : g≠0)
    (p : Roots k s r (ExitLine.center v (offset m v δ)) (ExitLine.liftSq v (offset m v δ)))
    (f : response k D s r P m v v (offset m v δ) g)
    (u : response k D s r Q m v (offset m v δ) (offset m v δ) g) :
    ∃ W, variation D s W ∧
      vol (tangent k s (ImpulseSieve.speed v) (ExitPlane.slope v (offset m v δ)))
        (curve k s (ImpulseSieve.speed v) (ExitPlane.slope v (offset m v δ))
          (ImpulseSieve.speed (offset m v δ)))
        (W ∘ impact s P Q)≠0 :=
  span h _ _ _ _ _ (rates h p f) (rates h p u) (ExitLift.leading h l d n p f)

end
end Three.ExitRank
