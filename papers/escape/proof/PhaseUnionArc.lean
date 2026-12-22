import PhaseUnionChoose

/-! A changing choice of line or base on a connected ordinary interval. -/
namespace Three.PhaseUnion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample IsoCartesian
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


lemma detected (c : m.CartesianMotion I p v) (i : s∈I)
    (n : ¬Straight (arc I p v)) (h : MirrorUnion.lineOrPair (arc I p v)) :
    IsoCartesian.detected (arc I p v) := by
  have f:=Trace.valid c
  have primeA : (equationsOf (arc I p v)).IsPrime:=by
    rw [exact_ideal c i]
    exact prime _ _
  have k : MirrorUnion.gaps∈equationsOf (arc I p v):=by
    apply MirrorUnion.away f primeA n
    intro r e b
    exact (MirrorUnion.criterion (f r e)).mpr ((h _ e).resolve_left b)
  exact fun r e=>(MirrorUnion.criterion (f r e)).mp (k _ (Set.mem_image_of_mem relative e))

theorem arc_iff (c : m.CartesianMotion I p v) (i : s∈I) :
    MirrorUnion.lineOrPair (arc I p v) ↔ test m (p s,v s) := by
  by_cases a : Straight (arc I p v)
  · exact iff_of_true (fun _ e=>.inl (a _ e)) (.inl ((LineComplete.orbit c i).1.mp a))
  constructor
  · intro b
    obtain ⟨t,h⟩:=(IsoCartesian.arc_iff c i).mp (detected c i a b)
    exact .inr (h.imp_right (fun d=>⟨t,d⟩))
  intro b
  have e:=(Or.resolve_left b (fun k=>a ((LineComplete.orbit c i).1.mpr k)))
  have h:IsoCartesian.detected (arc I p v) := by
    apply (IsoCartesian.arc_iff c i).mpr
    rcases e with z|⟨t,d⟩
    · exact ⟨.x,.inl z⟩
    exact ⟨t,.inr d⟩
  exact fun _ e=>.inr (h _ e)

theorem unique (a : m.Valid r) : test m r ↔ ∃! T,describes m r T := by
  constructor
  · intro q
    obtain ⟨T,d⟩:=choose a q
    exact ⟨T,d,fun _ e=>(exact_set a e).symm.trans (exact_set a d)⟩
  rintro ⟨T,g,_⟩
  exact selected a g

end
end Three.PhaseUnion
