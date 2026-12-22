import MirrorUnionArc

/-! Three explicit kinds of equation families. The line option includes both fixed and changing shape. -/
namespace Three.MirrorUnion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial IsoCartesian
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


def describes (m : Data) (r : Snapshot) (T : Set Snapshot) :=
  (LineComplete.permitted m r ∧ T=LineComplete.family m r) ∨
  (IsoEqual.test r ∧ T={b | EqualOrbit.Target m r b}) ∨
  (m.angular r.1 r.2=0 ∧ ¬LineLaunch.AlongLine r ∧ ¬IsoEqual.test r ∧
    ∃ t,Match m t {r} ∧ T=IsoHull.family m (m.energy r.1 r.2) t r)

theorem find (w : test m r) : ∃ T,describes m r T := by
  by_cases a : LineComplete.permitted m r
  · exact ⟨_,.inl ⟨a,rfl⟩⟩
  by_cases z : IsoEqual.test r
  · exact ⟨_,.inr (.inl ⟨z,rfl⟩)⟩
  obtain ⟨k,i⟩:=((Or.resolve_left w a).resolve_left z)
  obtain ⟨t,d⟩:=Axial.choose.mp i
  exact ⟨_,.inr (.inr ⟨k,fun b=>a (.inr b),z,t,d,rfl⟩)⟩

theorem exact_set {T : Set Snapshot} (v : m.Valid r) (d : describes m r T) : hull m r=T := by
  rcases d with ⟨k,rfl⟩ | ⟨i,rfl⟩ | ⟨z,n,j,t,u,rfl⟩
  · exact LineComplete.identified v k
  · exact Set.ext fun _=>EqualOrbit.full v i
  exact IsoHull.identified ⟨v,rfl,z⟩ n u j

theorem included {T : Set Snapshot} (v : m.Valid r) (d : describes m r T) :
    within m T := by
  rw [←exact_set v d]
  rcases d with ⟨k,_⟩ | ⟨i,_⟩ | ⟨z,_,_,t,u,_⟩
  · obtain ⟨⟨I,p,f,j,y,c⟩,e⟩:=LineAll.decide_line v
    have l:=straight_hull c j ((e c j y).1.mpr k)
    rw [y] at l
    exact fun b h=>.inl (l b h)
  · exact fun b h=>.inr (.inl ((IsoEqual.exact_hull v).mpr i b h))
  have l : r∈m.shell (m.energy r.1 r.2) 0:=⟨v,rfl,z⟩
  exact fun b k=>.inr (.inr ⟨(level l k).2.2,t,(IsoJets.from_state l u).dist b k⟩)

end
end Three.MirrorUnion
