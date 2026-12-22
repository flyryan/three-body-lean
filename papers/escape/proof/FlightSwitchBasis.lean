import FlightTestFinal

/-! Three projections determine a vector at a noncollinear pair. -/
namespace Three.FlightSwitch
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier SpanSpace TwinFlip FlightLevel
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {u z : V ℝ} {ε : ℝ} {i : Edge}

lemma unique (w : Window v)
    (h : edgeAt v .x ⋆₃ u = edgeAt v .x ⋆₃ z)
    (j : edgeAt v .y ⋆₃ u = edgeAt v .y ⋆₃ z)
    (k : pole v ⋆₃ u = pole v ⋆₃ z) : u=z := by
  apply smul_right_injective (V ℝ) (ImpulseGeometry.self_ne w.area)
  rw [show pole v = edgeAt v .x ×₃ edgeAt v .y from rfl] at k ⊢
  dsimp only
  conv_lhs => rw [spatial_basis]
  conv_rhs => rw [spatial_basis]
  rw [h,j,k]

def swap (v : Point) (z : V ℝ) := (ExitMirror.turn z).comp (flip (chord v))

lemma good (e : m.m₁=m.m₃) (v : Point) (z : V ℝ) :
    TailAction.Good m (swap v z) := by
  have f := FlightAngle.reflection m z
  have l := TwinFlip.preserves e (chord v)
  exact ⟨fun u => f.apart (l.apart u),fun x => by
    rw [swap,LinearMap.comp_apply,LinearMap.comp_apply,l.force,f.force]⟩

lemma equal (e : swap v z b=b) : balance b=0 := by
  have l : edgeAt b .x = mirror z (mirror (chord v) (edgeAt b .y)) := by
    nth_rw 1 [←e]
    rw [swap,LinearMap.comp_apply,ExitMirror.edge,edge_flip,other]
  rw [balance,ImpulseSieve.speed,ImpulseSieve.speed,norm2,norm2,l,mirror_dot,mirror_dot,sub_self]

def choice (v : Point) (z : V ℝ) (ε : ℝ) :=
  ExitMirror.turn z v=v ∧ ∀ q : V ℝ, pole v ⋆₃ mirror z q = ε*(pole v ⋆₃ q)

lemma none (v : Point) : choice v 0 1 := by
  refine ⟨?_,fun q => by simp [mirror]⟩
  apply ExitMirror.edge_ext <;> rw [ExitMirror.edge] <;> simp [mirror]

lemma negative (w : Window v) : choice v (pole v) (-1) := by
  refine ⟨ExitNormal.fixed v,?_⟩
  intro q
  have h := ImpulseGeometry.self_ne w.area
  rw [mirror,dot_sub,dot_mul,div_mul_cancel₀ _ h]
  ring
end
end Three.FlightSwitch
