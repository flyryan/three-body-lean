import PhaseExclusionMidpoint

/-! A rotating aligned start enters the changing family exactly when the altitude or its rate is active. -/
namespace Three.PhaseExclusion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ}


lemma perpendicular (l : ℓ≠0) (a : x ×₃ ℓ=0) (b : ℓ ⋆₃ y=0) : x ⋆₃ y=0 := by
  obtain ⟨c,v⟩:=multiple l a
  rw [v,mul_dot,b,mul_zero]

lemma orthogonal (l : ℓ≠0) (z : Sector t j ℓ r) : IsoJets.orthogonal t r := by
  have a:=perpendicular l z.1.1 z.1.2
  have b:=perpendicular l z.2.1 z.1.2
  have c:=perpendicular l z.1.1 z.2.2
  have d:=perpendicular l z.2.1 z.2.2
  cases j
  · exact ⟨a,b,c,d⟩
  exact ⟨(dot_comm _ _).trans a,(dot_comm _ _).trans c,
    (dot_comm _ _).trans b,(dot_comm _ _).trans d⟩

theorem centered (a : m.Valid r) (z : IsoJets.orthogonal t r) (e : LineLaunch.test m r) :
    Axial.H t r.1.pair=0 ∧ Axial.H t r.2.pair=0 := by
  rcases e with ⟨p,u,_⟩
  have b : area r=0:=by
    change Ruler.x r.1.pair ×₃ Ruler.y r.1.pair=0
    rw [p,cross_scaled,cross_self,smul_zero]
  have n:=(Umbilic.pos (Axial.base_ne a t)).ne'
  obtain ⟨c,w⟩:=Symmetry.Gram.Coordinates.proportional (Axial.aligned b t) n
  have k:=z.1
  rw [w,dot_mul] at k
  have d:=w.trans (by rw [(mul_eq_zero.mp k).resolve_right n,zero_smul] : c • B t r.1.pair=0)
  have v:=smul_left_injective ℝ (Ruler.x_ne a) (p.symm.trans ((zero _ _).mp d))
  exact ⟨d,(zero _ _).mpr (u.trans (congrArg (fun k:ℝ=>k • Ruler.x r.2.pair) v))⟩

theorem criterion (s : r∈m.shell h ℓ) (l : ℓ≠0)
    (w : twin m t=Jacobi.opposite m (Axial.right t)) (z : Sector t j ℓ r) :
    PhaseSector.turns m t r ↔ Axial.H t r.1.pair≠0 ∨ Axial.H t r.2.pair≠0 := by
  have o:=orthogonal l z
  constructor
  · intro a
    by_contra! k
    exact a.2.1 (midpoint s.1 w k.1 k.2)
  intro b
  refine ⟨s.2.2.trans_ne l,?_,unequal s l w (fixed l z),w,o⟩
  intro e
  obtain ⟨c,d⟩:=centered s.1 o e
  exact b.elim (fun k=>k c) (fun k=>k d)

end
end Three.PhaseExclusion
