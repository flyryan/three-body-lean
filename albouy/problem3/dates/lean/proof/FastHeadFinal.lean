import FastHeadCompare
import FastHeadExtend
import FastHeadProduct

/-! Constant derivatives on the full product force constancy of the quotient. -/
namespace Three.FastHead
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid MvPolynomial
variable {m : Data} {n : ℕ} {b : Fin (n+1) → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {x : ℝ → Block n} {F G P Q : Code (n+1)} {l r d : ℝ}
variable {z : Snapshot} {t : ℝ}

def Rigid (m : Data) (S : Set Snapshot) {n : ℕ} (b : Fin n → ℝ) :=
  ∀ {F G P Q : Code n} {d : ℝ}, Pair m b F P → Pair m b G Q →
    drift S d F G P Q → ¬Vanishes S G →
    d = 0 ∧ ∃ c : ℝ, ∀ w, On S w → value w F = c * value w G

theorem rigid (H : Region m S) (w : b 0 ≠ 0) (o : l < r)
    (u : Runs m S (Fin.tail b) (Ioo l r) x) (y : Full S (Ioo l r) x) :
    Rigid m S b := by
  intro F G P Q d h k i v
  have a := FastGrid.separate H.window H.valid w h k i o u y
  obtain ⟨t,j,g⟩ := witness H y.covers v
  obtain ⟨e,c,f⟩ := H.unscale w g (first_rate H h k u isOpen_Ioo j a i)
  exact ⟨e,c,total H a (u.stays _ j) g f⟩

end
end Three.FastHead
