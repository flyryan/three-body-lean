import FastCatalogWide

/-! A zero rate freezes one reading, and repeated rates duplicate it. -/
namespace Three.FastCatalog
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

theorem nonzero (u : Runs m S c I x) (d : Full S I x)
    (e : ∀ z ∈ S, m.Valid z) (w : Wide S)
    {i : Fin n} {z : Snapshot} (j : ∀ t ∈ I, x t i = z) : False := by
  obtain ⟨f,a,p,b,q,y⟩ := w
  have r (z' : Snapshot) (k : z' ∈ S) :
      observe (relative z') f = observe (relative z) f := by
    let F : Code n := Sampled.lift i f - MvPolynomial.C (observe (relative z) f)
    have h : Vanishes S F := by
      apply d.covers
      intro t v
      unfold F
      rw [map_sub,FastGrid.block _ _ (u.valid t v i),FastGrid.literal,j t v,sub_self]
    have l := h (fun _ => z') (fun _ => k)
    unfold F at l
    rw [map_sub,FastGrid.block _ _ (e _ k),FastGrid.literal,sub_eq_zero] at l
    exact l
  exact y ((r _ p).trans (r _ q).symm)

theorem separate (u : Runs m S c I x) (d : Full S I x)
    (e : ∀ z ∈ S, m.Valid z) (w : Wide S)
    {i j : Fin n} (z : ∀ t ∈ I, x t i = x t j) : i = j := by
  by_contra b
  obtain ⟨f,a,p,r,q,y⟩ := w
  have t : Vanishes S (Sampled.lift i f - Sampled.lift j f) := by
    apply d.covers
    intro t v
    rw [map_sub,FastGrid.block _ _ (u.valid t v i),FastGrid.block _ _ (u.valid t v j),z t v,sub_self]
  let l := fun k => if k = i then a else r
  have c : On S l := fun k => by dsimp [l]; split <;> assumption
  have h := t l c
  rw [map_sub,FastGrid.block _ _ (e _ (c i)),FastGrid.block _ _ (e _ (c j)),sub_eq_zero] at h
  exact y (by simpa [l,Ne.symm b] using h)

theorem required (o : m.CartesianMotion I p v)
    (e : ∀ z ∈ S, m.Valid z) (w : Wide S) (a : ∀ t ∈ I, (p t,v t) ∈ S)
    (d : Full S (Sampled.times I s c) (Sampled.readings p v s c)) :
    (∀ i, c i ≠ 0) ∧ Function.Injective c := by
  have u := sample o a s c
  constructor
  · intro i b
    exact nonzero u d e w (i:=i) (z:=(p s,v s)) (fun t _ => by simp [Sampled.readings,b])
  intro i j b
  exact separate u d e w (fun t _ => by simp [Sampled.readings,b])

end
end Three.FastCatalog
