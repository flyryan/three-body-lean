import FlightSwitchBasis

/-! A possible extra plane reflection accounts for the two signs of the normal projection. -/
namespace Three.FlightSwitch
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier SpanSpace TwinFlip FlightLevel
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {u z : V ℝ} {ε : ℝ} {i : Edge}

lemma exchange_projection (o : balance v=0) (c : choice v z ε) (b : Point) (i : Edge) :
    edgeAt v .x ⋆₃ edgeAt (swap v z b) i = edgeAt v .y ⋆₃ edgeAt b (other i) ∧
    edgeAt v .y ⋆₃ edgeAt (swap v z b) i = edgeAt v .x ⋆₃ edgeAt b (other i) ∧
    pole v ⋆₃ edgeAt (swap v z b) i = ε*(pole v ⋆₃ edgeAt b (other i)) := by
  have j (i : Edge) : mirror z (edgeAt v i) = edgeAt v i := by rw [←ExitMirror.edge,c.1]
  have r := interchange (u:=edgeAt v .x) (w:=edgeAt v .y) (sub_eq_zero.mp o)
  have a : mirror (chord v) (edgeAt v .x)=edgeAt v .y := r.1
  have d : mirror (chord v) (edgeAt v .y)=edgeAt v .x := r.2
  have k : mirror (chord v) (pole v) = pole v := by
    rw [mirror,chord,sub_dot,ExitColumn.dot_pole,ExitColumn.dot_pole]
    simp
  rw [swap,LinearMap.comp_apply,ExitMirror.edge,edge_flip,c.2]
  refine ⟨?_,?_,?_⟩
  · rw [←j .x,mirror_dot,←d,mirror_dot]
  · rw [←j .y,mirror_dot,←a,mirror_dot]
  rw [←k,mirror_dot,k]

theorem fixed (w : Window v) (o : balance v=0) (p : FlightLevel.projected v b)
    (c : choice v z ε)
    (a : ε*(ImpulseSieve.area b v .y)=ImpulseSieve.area b v .x)
    (d : ε*(ImpulseSieve.area b v .x)=ImpulseSieve.area b v .y) : swap v z b=b := by
  have h : edgeAt v .x ⋆₃ edgeAt b .x = edgeAt v .y ⋆₃ edgeAt b .y := sub_eq_zero.mp p.1
  obtain ⟨u,s,r⟩ := exchange_projection o c b .x
  obtain ⟨y,t,l⟩ := exchange_projection o c b .y
  exact ExitMirror.edge_ext (unique w (u.trans h.symm) (s.trans p.2) (r.trans a))
    (unique w (y.trans p.2.symm) (t.trans h) (l.trans d))
end
end Three.FlightSwitch
