import GramReading

/-! A proper prime invariant under the three rotations has an extra
polynomial equation among the dot products. -/
namespace Three.Symmetry.Gram.Coordinates
noncomputable section
open RealPhase RealPhase.Data
variable {A : Type} [CommRing A] {b : Coordinates A} {P J : Ideal A}
  {S : Subring A} {r : A →+* ℝ} {n v : V ℝ}

lemma Good.enough (g : b.Good r n v) (p : b.Point P r) (i : J≤P)
    (s : b.Pairs S) : Enough (b.frame S n v) J := by
  intro E _ _ φ Z d k fixed
  have w := ((sub (S:=S) (b.read n b.x)).trans (sub (b.read v b.x))).trans (sub (b.read n b.y))
  have t := s.reading d k (fun f a => fixed _ (w a))
  have ux := t.axis (n:=n) (x:=b.x) (fixed _ (sub _ (sub _ (mem _))))
  have vx := t.axis (n:=v) (x:=b.x) (fixed _ (sub _ (mem _)))
  have uy := t.axis (n:=n) (x:=b.y) (fixed _ (mem _))
  have u := t.nz p i (f:=((b.c ∘ n) ×₃ (b.c ∘ v)) ⋆₃ b.x) (by
    rw [map_dot,map_cross,p.vec,p.vec];exact g.axes)
  have q := t.nz p i (f:=(b.x ×₃ b.y) ⋆₃ (b.c ∘ n)) (by
    rw [map_dot,map_cross,p.vec];exact g.right)
  rw [map_dot,map_cross] at u q
  have x := perp_zero u ux vx (ortho d (t.dot _ b.hx _ b.hx))
  have y := t.dot _ b.hx _ b.hy
  rw [dif_dot d,x,zero_dot,zero_add] at y
  exact t.still p i x (perp_zero q y (ortho d (t.dot _ b.hy _ b.hy)) uy)

theorem full (p : b.Point P r) (q : P.IsPrime) (j : J.IsPrime) (l : J<P)
    (s : b.Pairs S) (v : ∀ w, b.Action P S (b.c ∘ w)) : ¬Agrees S P J := by
  intro a
  obtain ⟨_,_,g,w⟩ := moving p q a v
  exact detect b.c j l w (g.enough p l.le s)

#print axioms full
end
end Three.Symmetry.Gram.Coordinates
