import LineShapeFinal

/-! A time constant on the minimal family has one value throughout that family -/
namespace Three.LineOrbit
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape
variable {m : Data} {h : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


lemma constant (q : m.Valid r) (i : b ∈ hull m r) (f : Phase)
    (z : m.derivative f ∈ Trace.ideal m r) : observe (relative b) f = observe (relative r) f := by
  let c := observe (relative r) f
  have g : f - sc c ∈ Trace.ideal m r := by
    intro l
    cases l with
    | zero =>
      change observe (relative r) (f-sc c) = 0
      rw [map_sub,read_scalar q]
      exact sub_self _
    | succ l =>
      rw [Function.iterate_succ_apply,m.law.sub,m.dsc,sub_zero]
      exact z l
  have a := i.2 g
  rw [RingHom.mem_ker,map_sub,read_scalar i.1,sub_eq_zero] at a
  exact a

def direction (r : Snapshot) := Place.bearing .x r.1.pair

lemma read_direction (q : m.Valid r) (i : Fin 3) :
    observe (relative r) (Place.frame .x 0 (.inl i)) = direction r i := by
  rw [direction,←Place.shot q]
  exact congrFun (Place.readFrame (observe (relative r)) .x 0) (.inl i)

end
end Three.LineOrbit
