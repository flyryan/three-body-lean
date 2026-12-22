import ExitAxisDiagram

/-! A prescribed Cartesian direction can contribute no information on an entire motion. -/
namespace Three.ExitAxis
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ImpulseGeometry ImpulseSieve RealPhase.Data RealPhase.Data.Frame
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}


lemma lost (k : Fin 3) {x : V ℝ} (e : x ⋆₃ pole (tips k)=0) : x k=0 := by
  rw [pole_value,dot_mul,dot_unit] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

def absent (k : Fin 3) (w : Triple) := w.a k=w.b k ∧ w.b k=w.c k

lemma vanishes (k : Fin 3) {p u : Triple} (e : inPlane (pole (tips k)) (p,u)) :
    absent k p ∧ absent k u := by
  obtain ⟨a,b,c,d⟩:=e
  exact ⟨⟨(sub_eq_zero.mp (lost k a)).symm,(sub_eq_zero.mp (lost k b)).symm⟩,
    ⟨(sub_eq_zero.mp (lost k c)).symm,(sub_eq_zero.mp (lost k d)).symm⟩⟩

theorem example_in_plane (m : Data) (k : Fin 3) :
    ∃ v : Point, Scalene v ∧ ∃ I : Set ℝ, ∃ p u : ℝ → Triple,
      m.CartesianMotion I p u ∧ Ici (0:ℝ)⊆I ∧
      Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v) ∧
      ∀ t∈I, absent k (p t) ∧ absent k (u t) ∧
        (cartEquations (Trace.arc I p u)).height=6 := by
  obtain ⟨I,p,u,c,j,l,e⟩ := (ExitBoth.examples m (scalene k)).1
  refine ⟨tips k,scalene k,I,p,u,c,j,l,?_⟩
  intro t i
  obtain ⟨h,d⟩:=vanishes k (e t i).1
  exact ⟨h,d,(e t i).2⟩

end
end Three.ExitAxis
