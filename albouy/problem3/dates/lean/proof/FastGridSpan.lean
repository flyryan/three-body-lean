import FastGridRuns

/-! A fully determining shorter schedule yields a space without an affine clock. -/
namespace Three.FastGrid
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data MvPolynomial
variable {m : Data} {n : ℕ} {c : Fin n → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {t s : ℝ} {p v : ℝ → Triple} {F G P Q : Code n}
variable {x : ℝ → Block n} {l r : ℝ}


def series (x : ℝ → Block n) (F : Code n) : ℝ → ℝ :=
  fun t => value (x t) F

def span (x : ℝ → Block n) : FastTerms.Span where
  carrier := Set.range (series x)
  zero_mem' := ⟨0,funext fun _ => map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g,funext fun _ => map_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨f,rfl⟩
    refine ⟨C a*f,?_⟩
    ext t
    rw [Pi.smul_apply,smul_eq_mul,series,map_mul,literal]
    rfl

theorem mem (x : ℝ → Block n) (F : Code n) : series x F ∈ span x := ⟨F,rfl⟩

theorem mem_const (x : ℝ → Block n) (a : ℝ) : (fun _ => a) ∈ span x :=
  ⟨C a,funext fun t => literal (x t) a⟩

theorem mem_mul {f g : ℝ → ℝ} (i : f ∈ span x) (j : g ∈ span x) :
    f*g ∈ span x := by
  obtain ⟨a,rfl⟩ := i
  obtain ⟨b,rfl⟩ := j
  exact ⟨a*b,funext fun t => map_mul (value (x t)) a b⟩

theorem span_analytic (u : Runs m S c I x) (o : IsOpen I) :
    ∀ f ∈ span x, AnalyticOnNhd ℝ f I := by
  rintro _ ⟨F,rfl⟩
  exact u.analytic o _

theorem Full.noAffine (h : Full S (Ioo l r) x) (a : l < r)
    (b : ∀ t ∈ Ioo l r, On S (x t)) : FastMesh.NoAffine l r (span x) := by
  rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩ y w z e
  let k := blank n f - (C w * X none + C z) * blank n g
  have read (t : ℝ) (q : Block n) :
      Sampled.point t q k = value q f - (w*t+z)*value q g := by
    unfold k
    rw [map_sub,map_mul,map_add,map_mul,erase_at,erase_at]
    simp only [Sampled.point,eval_C,eval_X]
    rfl
  have total := h k (fun t i => by rw [read]; exact sub_eq_zero.mpr (e t i))
  obtain ⟨a,u⟩ := exists_between a
  obtain ⟨t,n,i⟩ := ((y a u).and_eventually (isOpen_Ioo.mem_nhds u)).exists
  have j := total 0 _ (b t i)
  have l₀ := total 1 _ (b t i)
  rw [read] at j l₀
  exact (mul_eq_zero.mp (show w * value (x t) g = 0 by linear_combination j - l₀)).resolve_right n

end
end Three.FastGrid
