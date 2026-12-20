import LineRatesHold

/-! Algebraic rates at zero energy force the Jacobi shape determinant to vanish -/
namespace Three.LineAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic LineOrder Jacobi
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E} {σ : Edge → ℝ} {F Z : E → E} {m : Data} {h : ℝ} {S : Set Snapshot}


variable [LinearOrder E] [IsStrictOrderedRing E]

lemma realize (w : Ruler.At m h 0 S φ) (t : ∀ e, 0 < φ (rootVar e))
    (u : m.Persists S) (a : Ruler.Straight S) :
    ∃ F g f σ, Frame m h φ F g f σ := by
  obtain ⟨F,o⟩ := Jacobi.time w.level u w.kernel
  obtain ⟨g,l⟩ := Mix.factor m (scalar φ)
  obtain ⟨f,r⟩ := matched l
  obtain ⟨σ,i,b⟩ := Collinear.signs w a
  have y := a.fixed w.level (Axial.first_order w.valid u)
  exact ⟨F,g,f,σ,⟨o,l⟩,r,i,b,held w y o,t⟩

theorem Frame.forced (d : Frame m 0 φ F g f σ) (w : Ruler.At m 0 0 S φ)
    (q : algebraicRates S) : change g φ = 0 := by
  by_contra k
  obtain ⟨Z,z,t,i,j,b⟩ := d.freedom k
  have e := d.velocity z t (pinned w q z (d.pin z t i j))
  exact b.elim (fun h => h e.1) (fun h => h e.2)

theorem forced (w : Ruler.At m 0 0 S φ) (t : ∀ e, 0 < φ (rootVar e))
    (u : m.Persists S) (a : Ruler.Straight S) (q : algebraicRates S) :
    ∃ F g f σ, Frame m 0 φ F g f σ ∧ change g φ = 0 := by
  obtain ⟨F,g,f,σ,d⟩ := realize w t u a
  exact ⟨F,g,f,σ,d,d.forced w q⟩

end
end Three.LineAxis
