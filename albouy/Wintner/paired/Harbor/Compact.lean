module

public import Harbor.Survey

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
def capped {E : Type} [Norm E] (f : ℝ→E) :=
  ∃ A : ℝ, ∀ᶠ t in atTop, ‖f t‖≤A

lemma capped.limit {E : Type} [NormedAddCommGroup E] [ProperSpace E] {f : ℝ→E}
    (h : capped f) {l : Ultrafilter ℝ} (a : ↑l ≤ (atTop : Filter ℝ)) :
    ∃ X, Tendsto f (↑l) (𝓝 X) := by
  obtain ⟨A,k⟩:=h
  have m : ↑(l.map f) ≤ 𝓟 (Metric.closedBall (0:E) A) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact (k.filter_mono a).mono fun x hx=>by simpa [Metric.mem_closedBall] using hx
  obtain ⟨X,_,p⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_closedBall (0:E) A) (l.map f) m
  exact ⟨X,p⟩

end Harbor
