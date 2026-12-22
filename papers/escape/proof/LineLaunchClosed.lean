import LineLaunchEuler

/-! An Euler snapshot fixes the signed ratio throughout its full algebraic hull. -/
namespace Three.LineLaunch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineOrbit Filter Topology
variable {m : Data} {h : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {t : ℝ} {ℓ : V ℝ}


def residual (t : ℝ) (i : Fin 3) := position (.inr i)-sc t*position (.inl i)

lemma read_residual (m : Data) {a : State} (v : regular a) (i : Fin 3) :
    observe a (residual t i) = y a.1 i-t*x a.1 i := by
  unfold residual
  have e : Apart (m.body a.1).pair := by rw [m.body_pair]; exact v
  have k : m.Valid (m.restore a) :=
    ⟨(m.body a.1).admissible.mp e,m.body_centered _,m.body_centered _⟩
  have q : observe a ∘ position = a.1 := by
    have z := read_q k
    rw [m.rel_restore] at z
    exact z.trans (m.body_pair _)
  have d := read_scalar k t
  rw [m.rel_restore] at d
  rw [map_sub,map_mul,d,show observe a (position (.inr i)) = y a.1 i from congrFun q (.inr i),
    show observe a (position (.inl i)) = x a.1 i from congrFun q (.inl i)]

theorem on_hull (v : m.Valid r) (d : Alike m r t) (h : b ∈ hull m r) :
    y b.1.pair=t • x b.1.pair := by
  have e : relative r ∈ locus t := ⟨r.1.admissible.mpr v.1,d.pos,d.vel⟩
  have u : Vanish (locus t) ≤ RingHom.ker (observe (relative r)) := by
    intro f hf
    exact RingHom.mem_ker.mpr (vanish_iff e f hf)
  have w : Vanish (locus t) ≤ Trace.ideal m r :=
    Symmetry.maximal m.law u (kept (d.central v))
  funext i
  have g : residual t i ∈ Vanish (locus t) := by
    intro a k
    rw [read_residual (m:=m) k.1,k.2.1,Pi.smul_apply,smul_eq_mul,sub_self]
  have l : observe (relative b) (residual t i) = 0 := RingHom.mem_ker.mp (h.2 (w g))
  rw [read_residual (m:=m) (a:=relative b) (b.1.admissible.mpr h.1.1)] at l
  exact sub_eq_zero.mp l

end
end Three.LineLaunch
