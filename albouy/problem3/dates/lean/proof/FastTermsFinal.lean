import FastTermsBridge

/-! No constant drift depending genuinely on the second set of observations. -/
namespace Three.FastTerms
noncomputable section
open Filter Topology Set PoleClock FastTurn PoleChart RealPhase RealPhase.Data FastSlide FastFlow FastRow
variable {m : Data} {S : Set Snapshot} {c d : ℝ} {J : Set ℝ} {M N : Span}
variable {F G P Q : Signal} {v u : ℝ → ℝ} {g : Phase}


open FastMesh

variable {l r : ℝ}

def Cross (S : Set Snapshot) (J : Set ℝ) (F G : Signal) :=
  ∀ x ∈ relative '' S, ∀ t ∈ J, ∀ u ∈ J, F x t * G x u = G x t * F x u

/-- A constant derivative on the joint level forces independence from
the other observation time, as a polynomial identity on that level. -/
theorem fixed (B : Window m S) (v : ∀ z ∈ S, m.Valid z)
    (j : l < r) (nc : c ≠ 0)
    (a : SumOf m c (Ioo l r) M F P) (b : SumOf m c (Ioo l r) M G Q)
    (h : Identity S (Ioo l r) d F G P Q) (u : ∀ f ∈ M, AnalyticOnNhd ℝ f (Ioo l r))
    (no : NoAffine l r M) : Cross S (Ioo l r) F G := by
  obtain ⟨M₁,e,i,p⟩ := a.finite
  obtain ⟨M₂,o,t,q⟩ := b.finite
  have n : M₁ ⊔ M₂ ≤ M := sup_le i t
  have x : NoAffine l r (M₁ ⊔ M₂) :=
    fun f h₁ g h₂ => no f (n h₁) g (n h₂)
  obtain ⟨ε,hε,lift⟩ := FastSlide.rigidity (E:=Core) (e.sup o) (fun z k => u _ (n k)) j x
  obtain ⟨U,w,k,m₀,y⟩ := B.short c ε nc hε
  have i₁ : SumOf m c (Ioo l r) (M₁ ⊔ M₂) F P := p.enlarge le_sup_left
  have i₂ : SumOf m c (Ioo l r) (M₁ ⊔ M₂) G Q := q.enlarge le_sup_right
  obtain ⟨d',f,g,w₁,w₂,x₁,x₂⟩ := together i₁ i₂ B
  have main := lift B.A c d nc U w k m₀ f g w₁ w₂
    (fun _ hw => movement i₁ i₂ x₁ x₂ h _ (k hw))
  intro z hz s hs t ht
  obtain ⟨a',i',b',e'⟩ := crossed B v i₁ i₂ w₁ w₂ x₁ x₂ s t
  apply sub_eq_zero.mp
  rw [i' z hz]
  by_contra ne
  obtain ⟨a,ha,m₀⟩ := y _ _ a' b' e' (fun l => ne (l z hz))
  exact main a ha ⟨s,hs,t,ht,m₀⟩

end
end Three.FastTerms
