import UmbilicSlice

/-! A prime above the zero of a selected moving distance, in a
ring containing all distance roots and all shape components. -/
namespace Three.Umbilic
noncomputable section
open SquareClasses Pole

variable {E : Type} [Field E] {D : E → E} {t : E} {R : Subring E} {r : I → E}

lemma adjoin_three (w : Regular D t R) (h : ∀ j, r j*r j∈R) :
    ∃ T : Subring E, R≤T ∧ Regular D t T ∧ ∀ j, r j∈T := by
  let s := h 0
  let e := old_mem s (h 1)
  let f := old_mem e (old_mem s (h 2))
  refine ⟨_,fun _ i => old_mem f (old_mem e (old_mem s i)),
    Pole.extend (Pole.extend (Pole.extend w s) e) f,?_⟩
  intro j
  fin_cases j
  · exact old_mem f (old_mem e (root_self s))
  · exact old_mem f (root_self e)
  exact root_self f

variable {c : ℝ →+* E} {m : Model E} {i : I} {a : V E} {Q : Ideal R}

structure Site (m : Model E) (D : E → E) (i : I) (Q : Ideal R) : Prop where
  prime : Q.IsPrime
  base : ∀ z, D z=0 → z∈R
  coord : Members R m.x
  roots : ∀ j, m.r j∈R
  zero : Vanish Q (m.r i)

lemma Site.faithful (u : Site m D i Q) (d : Law D) {z : E}
    (v : Vanish Q z) (w : D z=0) : z=0 :=
  v.base u.prime d u.base w

variable [LinearOrder E] [IsStrictOrderedRing E]
theorem Slice.site (v : Slice c m D a) (g : m.Geometry c) (p : m.Positive)
    (h : D (m.r i)≠0) :
    ∃ (T : Subring E) (A : Ideal T), Site m D i A := by
  let d := v.dir.law
  let B := Symmetry.Gram.more (constants d) (m.r i)
  have k : Regular D (m.r i) B := initial d h
  have l : m.p i ⋆₃ m.x∈B := by
    have u : m.p i ⋆₃ m.x=m.ρ-(m.r i)^2/(m.L i) := by
      rw [g.length,mul_div_cancel_left₀ _ (p.coeff _).ne',sub_sub_cancel]
    rw [u,div_eq_mul_inv]
    exact B.sub_mem (k.1 _ v.size) (B.mul_mem (B.pow_mem k.2.1 2)
      (k.1 _ (killInv d (g.ll _ _ v.dir))))
  obtain ⟨S,_,w,u⟩ := adjoining k d v.fixed (g.lp i _ v.dir)
    (pos (v.transverse g p h)).ne' (k.1 _ v.offset) l (by rw [g.size];exact B.pow_mem (k.1 _ v.size) 2)
  have b (j) : m.r j*m.r j∈S := by
    rw [←pow_two,g.length]
    exact S.mul_mem (w.1 _ (g.ll _ _ v.dir))
      (S.sub_mem (w.1 _ v.size) ((regular_dot w (g.lp j _ v.dir)).dot u))
  obtain ⟨T,e,f,l'⟩ := adjoin_three w b
  obtain ⟨A,y,z⟩ := place f
  exact ⟨T,A,y,f.1,u.within e,l',z⟩

#print axioms Slice.site
end
end Three.Umbilic
