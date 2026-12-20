import LinePhysicalCommon

/-! The actual family determines the ordered triple and the compatible mass tests. -/
namespace Three.LinePhysical
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic LineOrder LineAxis Jacobi Ruler Axial LineShape
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E}
  {σ : Edge → ℝ} {F : E → E} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}
  {i j k : I}


theorem joint (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : Straight S) (v : algebraicRates S)
    (b : ¬SingleShape S) : Tests m S := by
  obtain ⟨U,k,c⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h 0 S (germAt U) := ⟨s,k⟩
  obtain ⟨F,g,f,σ,d⟩ := LineAxis.realize w (fun j => c _ (Jacobi.pos_root w.valid j)) u a
  exact direct d w v (fun e => b (common d w p u e).single)

theorem zero (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : Straight S) (v : algebraicRates S) : Euler m S := by
  obtain ⟨U,k,c⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h 0 S (germAt U) := ⟨s,k⟩
  obtain ⟨F,g,f,σ,d⟩ := LineAxis.realize w (fun j => c _ (Jacobi.pos_root w.valid j)) u a
  exact common d w p u (forced d w v)

end
end Three.LinePhysical
