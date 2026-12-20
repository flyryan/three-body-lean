module

public import Ferry.Spin
public import Harbor.Answer

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable [Fintype ι]
lemma mean_force (m₀ : ∀ i, 0<m i) (i : ι) (u : Row ι ℝ) :
    mean m u i (force m u) = force m u i := by
  have e : ∑ j∈cluster u i,m j • force m u j=mass m u i • force m u i := by
    rw [mass,Finset.sum_smul]
    exact Finset.sum_congr rfl fun j h=>by unfold force;rw [inside.mp h]
  rw [mean,e,inv_smul_smul₀ (positive m₀ i u).ne']

lemma frame (p : Exterior m I q v u) (o i : ι) :
    Scope q (group m u o i q) (group m u o i v) (group m u o i (acc m q)) (u i-u o)
      (force m u i-force m u o) where
  toSurvey := p.survey o i
  force := by
    simpa only [group,smul_sub,mean_force p.run.mass] using (p.rate i).sub (p.rate o)

variable {k l : ι}

lemma capture (a : Pair u i j) (p : Exterior m I q v u)
    (s : ∀ᶠ t in atTop,flat (q t)) (g : ¬Plane I q) (h : (u l-u o) ⨯₃ (u k-u o)≠0) :
    Case q (group m u o l q) (group m u o l v) (group m u o l (acc m q))
      (group m u o k q) (group m u o k v) (group m u o k (acc m q))
      (Harbor.edge q i j) (Harbor.edge v i j) (Harbor.edge (acc m q) i j)
      (fun t=> Harbor.residual m u i j (q t))
      (u l-u o) (force m u l-force m u o) (u k-u o) (force m u k-force m u o) (m i+m j) where
  left := frame p o l
  right := frame p o k
  nz := h
  duo := a.duo p
  law := p.outcome a ⟨o,l,k,h⟩ s g
  record := p.locked o (p.survey o l) (p.survey o k) h (p.edge i j) (a.duo p).pos s g

end Ferry
