import FastOriginTwo

/-! Moving the origin to the first sampled date is an invertible linear change of variables. An autonomous identity can always be inserted. -/
namespace Three.FastOrigin
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

open MvPolynomial

/-- A polynomial after changing from a reference date to the actual first observation. -/
def offset (d : ℝ) : Form n →+* Form n := eval₂Hom C
  fun i => i.elim (X none - C d * X (some none)) fun k => X (some k)

theorem offset_read (s t d : ℝ) (y : Block n) (P : Form n) :
    point s t y (offset d P) = point (s - d*t) t y P := by
  have g : (point s t y).comp (offset d) = point (s - d*t) t y := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [offset,point]
    rintro (_|i) <;> simp [offset,point,Sampled.mark]
  exact DFunLike.congr_fun g P

/-- A state-only expression, ignoring both times. -/
def staticForm (P : Code n) : Form n :=
  eval₂ C (fun i => i.elim 0 fun k => X (some (some k))) P

theorem static_read (s t : ℝ) (y : Block n) (P : Code n) :
    point s t y (staticForm P) = value y P := by
  let H : Code n →+* Form n := eval₂Hom C (fun i => i.elim 0 fun k => X (some (some k)))
  have g : (point s t y).comp H = value y := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [H,point,literal]
    rintro (_|⟨i,k⟩) <;> simp [H,point,Sampled.mark,nil,letter]
  exact DFunLike.congr_fun g P

/-- The reference date need not itself be one of the observation dates. -/
def Windows (I : Set ℝ) (p v : ℝ → Triple) (S : Set Snapshot) (b : Fin n → ℝ) :=
  ∀ P : Form n,
    (∀ s, ∀ t ∈ Sampled.times I s b, point s t (Sampled.readings p v s b t) P = 0) ↔
      ∀ s t y, On S y → point s t y P = 0

theorem drop {G : Code (n+1)} (d : Windows I p v S b)
    (g : ∀ s, ∀ t ∈ Sampled.times I s b, value (Sampled.readings p v s b t) G = 0) :
    Vanishes S G := by
  intro y w
  rw [← static_read 0 0]
  apply (d (staticForm G)).mp _ 0 0 y w
  intro s t h
  rw [static_read]
  exact g s t h

end
end Three.FastOrigin
