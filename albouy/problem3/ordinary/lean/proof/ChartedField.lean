import ChartedLinear

/-! Extend the scaled derivation to any characteristic-zero field containing the new chart. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p f : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}


abbrev pos (g : UV L →+* F) := g.comp c
abbrev target (g : UV L →+* F) (S : Subring L) := (charts S).map g

structure Lift (ι : K →+* L) (b d : L) (g : UV L →+* F)
    (D : UV K → UV K) (δ : F → F) : Prop where
  inj : Function.Injective g
  law : Law δ
  chain : ∀ p, δ (g (subUV ι b p))=pos g d*g (subUV ι b (D p))

lemma lift_exists [CharZero F] (j : Function.Injective g) (n : b≠0)
    (ι : K →+* L) (d : L) (k : Law D) : ∃ δ, Lift ι b d g D δ := by
  have i : Function.Injective (g.comp (subUV ι b)) := j.comp (sub_injective ι n)
  obtain ⟨δ,f,w⟩ := extend_rule i ((k.post (g.comp (subUV ι b))).scale (pos g d))
  exact ⟨δ,j,f,w⟩

lemma old (g : UV L →+* F) (k : x∈S) : pos g x∈target g S :=
  across _ (chart_C k)

lemma new_u (g : UV L →+* F) (S : Subring L) : g U∈target g S :=
  across _ (chart_X _ _)

lemma new_v (g : UV L →+* F) (S : Subring L) : g UV.V∈target g S :=
  across _ (chart_X _ _)

lemma invariant (k : Law δ) (z : ∀ x∈S, δ (pos g x)∈target g S)
    (u : δ (g U)∈target g S) (v : δ (g UV.V)∈target g S) :
    Stable (target g S) δ := by
  have h : charts S≤(kept (target g S) k).comap g := by
    apply chart_contains
    · exact fun x m => ⟨old g m,z x m⟩
    · intro i
      fin_cases i
      · exact ⟨new_u g S,u⟩
      · exact ⟨new_v g S,v⟩
  rintro _ ⟨q,l,rfl⟩
  exact (h l).2

end
end Three.Charted
