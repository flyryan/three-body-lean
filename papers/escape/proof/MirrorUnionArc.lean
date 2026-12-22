import MirrorUnionSplit

/-! Apply the test on one connected ordinary interval without assuming a fixed branch. -/
namespace Three.MirrorUnion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial IsoCartesian
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


lemma equal (v : ∀ r∈S,m.Valid r) (q : (equationsOf S).IsPrime)
    (n : ¬Straight S) (a : within m S)
    (e : ∀ r∈S,m.angular r.1 r.2≠0) : IsoSample.Equal S := by
  intro r i b j
  have y : rootVar b-rootVar j∈equationsOf S := by
    apply away v q n
    intro u k l
    have f:=(a _ k).resolve_left l
    have g:=f.resolve_right (fun z=>e _ k z.1)
    rw [map_sub,Jacobi.root_value (v u k),Jacobi.root_value (v u k),g b j,sub_self]
  have h:=y _ (Set.mem_image_of_mem relative i)
  rwa [map_sub,Jacobi.root_value (v r i),Jacobi.root_value (v r i),sub_eq_zero] at h

lemma iso (v : ∀ r∈S,m.Valid r) (q : (equationsOf S).IsPrime)
    (n : ¬Straight S) (a : within m S) : detected S := by
  have y : gaps∈equationsOf S := by
    apply away v q n
    intro r k c
    apply (criterion (v _ k)).mpr
    rcases (a _ k).resolve_left c with g|g
    · exact ⟨.x,g _ _⟩
    exact g.2
  exact fun _ i=>(criterion (v _ i)).mp (y _ (Set.mem_image_of_mem relative i))

theorem enters (c : m.CartesianMotion I p v) (j : s∈I)
    (a : within m (arc I p v)) : test m (p s,v s) := by
  have u:=Trace.valid c _ (holds j)
  by_cases l : Straight (arc I p v)
  · exact .inl ((LineComplete.orbit c j).1.mp l)
  have q : (equationsOf (arc I p v)).IsPrime:=by rw [exact_ideal c j];exact prime _ _
  by_cases d : m.angular (p s) (v s)=0
  · have g:=iso (Trace.valid c) q l a
    obtain ⟨t,t₀⟩:=(IsoCartesian.arc_iff c j).mp g
    rcases t₀ with w|⟨w,f⟩
    · exact .inr (.inl w)
    have y:=IsoJets.matching u w f
    have k : (p s,v s)∈m.shell (m.energy (p s) (v s)) 0:=⟨u,rfl,d⟩
    exact .inr (.inr ⟨d,(IsoJets.through_state k).mp (Axial.choose.mpr ⟨t,y⟩)⟩)
  have e:=equal (Trace.valid c) q l a (fun _ i=> (at_level c j i).2.2.trans_ne d)
  exact .inr (.inl (IsoEqual.necessary (Trace.valid c) (stable c) e (holds j)))

end
end Three.MirrorUnion
