import IsoHullLine

/-! Coordinates on the algebraic hull are fixed by the initial axes and the energy. -/
namespace Three.IsoHull
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineLaunch IsoSample IsoDegrees Stretch
variable {m : Data} {h : ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {w : Bool → V ℝ}


lemma reference (k : r∈m.shell h 0) (l : ¬AlongLine r)
    (a : Match m t (hull m r)) (u : ¬algebraicRates (hull m r))
    (n : ∃ b∈hull m r,area b≠0) (i : b∈hull m r) :
    ref t r (Place.bearing t b.1.pair) (Axial.H t b.1.pair) ∧
    ref t r (Place.bearing t b.1.pair) (Axial.H t b.2.pair) := by
  obtain ⟨I,p,v,j,e,f,c⟩:=m.local_existence k.1
  have d : (p 0,v 0)=r:=Prod.ext e f
  subst r
  have y:=Stretch.axes n (level k) a
  obtain ⟨w,_,q,_,z,_,_⟩:=sample_both c j y (y.scales (level k) (cart_prime k) (persistent m _) u)
  have aux {T : V ℝ} (b₁ : ∃ x : ℝ,T=x • w true) :
      ref t (p 0,v 0) (Place.bearing t b.1.pair) T := by
    refine ⟨directed k a i,?_⟩
    rcases nontrivial k a l with b₂|b₂
    · exact Or.inl (convert_line b₂ (q _ (seed k.1) true) b₁)
    exact Or.inr (convert_line b₂ (z _ (seed k.1) true) b₁)
  exact ⟨aux (q _ i true),aux (z _ i true)⟩

theorem complete (k : r∈m.shell h 0) (l : ¬AlongLine r)
    (a : Match m t {r}) (z : ¬IsoEqual.test r) :
    Place.Directions m h t (hull m r) (ref t r) := by
  have d:=IsoJets.from_state k a
  have n : ∃ b∈hull m r,area b≠0:=by
    by_contra! y
    exact l ((IsoStart.aligned k).mp y)
  have u : ¬algebraicRates (hull m r):=
    mt (criterion (level k) (cart_prime k) (persistent _ _) n d).mp (mt (IsoEqual.exact_hull k.1).mp z)
  have P:=Place.canonical (level k) (cart_prime k) (closed k) n (persistent m r) u d
  have admit {W T} (j : ref t r W T) : Place.admits t (hull m r) W T := by
    have e:=(P.test _).mp (seed k.1)
    rcases j with ⟨rfl,⟨w,rfl⟩|⟨w,rfl⟩⟩
    · exact P.cone _ _ e.altitude w
    exact P.cone _ _ e.rate w
  constructor
  · rintro W T ⟨e,⟨y,rfl⟩|⟨y,rfl⟩⟩ x
    · exact ⟨e,Or.inl ⟨x*y,smul_smul _ _ _⟩⟩
    exact ⟨e,Or.inr ⟨x*y,smul_smul _ _ _⟩⟩
  intro b
  constructor
  · intro i
    have e:=(P.test _).mp i
    have f:=reference k l d u n i
    exact ⟨e.valid,e.energy,e.arms,e.base,e.line,e.right,f.1,f.2⟩
  intro e
  exact (P.test _).mpr ⟨e.valid,e.energy,e.arms,e.base,e.line,e.right,admit e.altitude,admit e.rate⟩

end
end Three.IsoHull
