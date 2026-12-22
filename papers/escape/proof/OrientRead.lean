import OrientMotion

/-! Positions and velocities reflect linearly in each observation block. Positive lengths stay fixed. -/
namespace Three.Orient
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace SpinEnergy Filter Topology
variable {m : Data} {r z : Snapshot} {n x y : V ℝ} {I : Set ℝ} {Q W : ℝ → Triple} {s t : ℝ} {k : ℕ} {c : Fin k → ℝ} {D : Set ℝ}


open Sampled MvPolynomial

def mirrorPair (n : V ℝ) (v : Point) : Point :=
  pack (mirror n (v ∘ Sum.inl)) (mirror n (v ∘ Sum.inr))

theorem pair (n : V ℝ) (q : Triple) :
    (swap n q).pair = mirrorPair n q.pair := by
  rw [Triple.pair,SpanSpace.swap,←mirror_sub,←mirror_sub]
  rfl

theorem distances (n : V ℝ) (q : Triple) (e : Edge) :
    RealPhase.dist (swap n q).pair e = RealPhase.dist q.pair e := by
  cases e <;> simp only [Triple.dist_x,Triple.dist_y,Triple.dist_z,SpanSpace.swap,
    len,←mirror_sub,mirror_dot]

def bend (n : V ℝ) (z : V (Sampled.Poly k)) (i : Fin 3) :=
  z i - C (2/(n ⋆₃ n)) * ((C ∘ n) ⋆₃ z) * C (n i)

def bendPair (n : V ℝ) (z : Idx → Sampled.Poly k) : Idx → Sampled.Poly k :=
  pack (bend n (z ∘ Sum.inl)) (bend n (z ∘ Sum.inr))

theorem bend_eval (n : V ℝ) (z : V (Sampled.Poly k)) (i : Fin 3)
    (v : Sampled.Var k → ℝ) :
    eval v (bend n z i) = mirror n (eval v ∘ z) i := by
  simp only [bend,map_sub,map_mul,eval_C,map_dot,mirror,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,Function.comp_def]
  ring

theorem bendPair_eval (n : V ℝ) (z : Idx → Sampled.Poly k) (i : Idx)
    (v : Sampled.Var k → ℝ) :
    eval v (bendPair n z i) = mirrorPair n (eval v ∘ z) i := by
  cases i <;> exact bend_eval n _ _ v

theorem value (u : r.1.apart) (j : Symbols) :
    observe (relative r) (symbols j) = ScaleRay.raw r.1 r.2 1 1 0 j := by
  simpa only [ScaleRay.radial_zero,ScaleRay.unit3] using
    (ScaleRay.read_raw r.1 r.2 1 1 0 u one_pos j)

end
end Three.Orient
