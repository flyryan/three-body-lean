import MixedGraphLinear

/-! The first launch belongs to the original set and the other launch is symmetric. -/
namespace Three.MixedGraph
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow SampleTerm SampleTuple SampleMode SampleSwap SampleLimit
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {ι : Type} {X Y A D : Input ι Point} {U : Point → Point} {L : Point →ₗ[ℝ] ℝ} {T : Point →ₗ[ℝ] Point}


def mirror (T : Point →ₗ[ℝ] Point) (v q : Point) (U : Point → Point)
    (s t : ℝ) (y z : Point) : Prop :=
  T y = y ∧ T (rate v U t y z) = rate v U t y z ∧
    smallBox t (y - ExitLine.line s v q) ∧ smallBox t (t • z)

def both (J : Ideal Phase) (n : V ℝ) (d : ℝ) (v q b : Point)
    (T : Point →ₗ[ℝ] Point) (U : Point → Point) (s t : ℝ) (x z y w : Point) : Prop :=
  accepted J n d v q U s t x z ∧ mirror T v q U s t y w ∧
  smallBox t (t⁻¹ • (x-y) - b) ∧ smallBox t (z-w)

theorem encode_mirror (u : measurable U) (a : Row Y) (e : Row D)
    (v q : Point) (T : Point →ₗ[ℝ] Point) :
    SampleTerm.Rule (fun s t x => mirror T v q U s t (Y s t x) (D s t x)) := by
  have l : Row (ι:=ι) (fun s _ _ => ExitLine.line s v q) :=
    ((Row.fixed v).scale Term.clock).add (Row.fixed q)
  have k := rate_rule u a e v
  exact ((vector T a).eq a).both (((vector T k).eq k).both
    ((box_rule (a.sub l)).both (box_rule (e.scale Term.scale))))

theorem encode_both (u : measurable U) (x : Row X) (z : Row A) (y : Row Y) (w : Row D)
    (J : Ideal Phase) (n : V ℝ) (d : ℝ) (v q b : Point) (T : Point →ₗ[ℝ] Point) :
    SampleTerm.Rule (fun s t r => both J n d v q b T U s t
      (X s t r) (A s t r) (Y s t r) (D s t r)) :=
  (accepting u x z J n d v q).both ((encode_mirror u y w v q T).both
    ((box_rule (((x.sub y).scale Term.scale.inv).sub (Row.fixed b))).both (box_rule (z.sub w))))

end
end Three.MixedGraph
