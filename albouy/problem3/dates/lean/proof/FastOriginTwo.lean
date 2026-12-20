import FastOriginForm

/-! A varying first date now allows a stationary slot. The offset and the origin both appear explicitly. -/
namespace Three.FastOrigin
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

/-- Increments may depend on the first date. Arbitrarily small uncountable
sets suffice. The first argument of the polynomial is also a free variable. -/
theorem two (H : Region m S) (u : m.Persists S) (j : Room S)
    (a : m.CartesianMotion I p v) (q : ∀ t ∈ I, (p t,v t) ∈ S)
    (r : equationsOf (Trace.arc I p v) = equationsOf S)
    (w : ∀ i, c i ≠ 0) (e : Function.Injective c)
    {A : Set ℝ} {B : ℝ → Set ℝ}
    (many : ¬A.Countable) (d : A ⊆ I) (wide : ∀ s ∈ A, ¬(B s).Countable)
    (slots : ∀ s ∈ A, B s ⊆ Sampled.times I s c)
    (P : Form (n+1))
    (law : ∀ s ∈ A, ∀ t ∈ B s,
      point s t (Fin.cons (p s,v s) (Sampled.readings p v s c t)) P = 0) :
    ∀ s t y, On S y → point s t y P = 0 := by
  have x := fibre H u j a q r w e
    (G:=fun s z t y => point s t (Fin.cons z y) P)
    (fun t y => ⟨free t y P,fun s z => free_read s z t y P⟩)
    (fun s z => ⟨hold s z P,fun t y => hold_read s z t y P⟩)
    many d wide slots law
  intro s t y k
  have i : Fin.cons (y 0) (fun j => y j.succ) = y := by
    funext v
    cases v using Fin.cases <;> simp
  rw [←i]
  exact x _ _ (k 0) t _ (fun l => k l.succ)

def Test (I : Set ℝ) (p v : ℝ → Triple) (S : Set Snapshot) (c : Fin n → ℝ) :=
  ∀ P : Form (n+1),
    (∀ s ∈ I, ∀ t ∈ Sampled.times I s c,
      point s t (Fin.cons (p s,v s) (Sampled.readings p v s c t)) P = 0) ↔
      ∀ s t y, On S y → point s t y P = 0

theorem all (H : Region m S) (u : m.Persists S) (j : Room S)
    (a : m.CartesianMotion I p v) (q : ∀ t ∈ I, (p t,v t) ∈ S)
    (r : equationsOf (Trace.arc I p v) = equationsOf S)
    (l : I.Nonempty) (w : ∀ i, c i ≠ 0) (e : Function.Injective c) :
    Test I p v S c := by
  have g : ¬I.Countable := by
    intro d
    obtain ⟨_,b,k⟩ := inside d a.op l
    exact k b
  have y (s) (i : s ∈ I) : ¬ (Sampled.times I s c).Countable := by
    intro d
    obtain ⟨_,b,k⟩ := inside d (Sampled.times_open a.op) ⟨0,Sampled.zero_mem i c⟩
    exact k b
  intro P
  refine ⟨two H u j a q r w e g Subset.rfl y (fun _ _ => Subset.rfl) P,?_⟩
  intro d s h t b
  exact d s t _ (FastHead.join (q _ h) ((sample a q s c).stays t b))

end
end Three.FastOrigin
