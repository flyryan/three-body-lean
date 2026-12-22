import ApsisViewFrame

/-! A Kepler frame is cut out by its second relative vectors and the prescribed spin. -/
namespace Three.ApsisView
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot}


open PhaseLift MvPolynomial

lemma pairs (q : Point) : position a B (x q)=q ↔ y q=side a B (x q) := by
  constructor
  · intro j
    exact (congrArg (@Ruler.y ℝ) j).symm
  intro g
  funext i
  cases i with
  | inl => rfl
  | inr j => exact congrFun g.symm j

lemma viewed (v : m.Valid r) :
    state m a B (x r.1.pair) (x r.2.pair)=r ↔
      y r.1.pair=side a B (x r.1.pair) ∧ y r.2.pair=side a B (x r.2.pair) := by
  rw [←pairs,←pairs]
  constructor
  · intro w
    exact ⟨(state_pos _ _ _ _ _).symm.trans (congrArg (fun z:Snapshot=>z.1.pair) w),
      (state_vel _ _ _ _ _).symm.trans (congrArg (fun z:Snapshot=>z.2.pair) w)⟩
  rintro ⟨i,o⟩
  rw [state,i,o,m.centered_body v.2.1,m.centered_body v.2.2]

lemma PX : Vec (fun r=>x r.1.pair) :=
  ⟨fun i=>MvPolynomial.X (.inr (.inl i)),fun r=>by funext i;exact eval_X _⟩

lemma PU : Vec (fun r=>x r.2.pair) :=
  ⟨fun i=>MvPolynomial.X (.inl (.inl i)),fun r=>by funext i;exact eval_X _⟩

lemma YP : Vec (fun r=>y r.1.pair) :=
  ⟨fun i=>MvPolynomial.X (.inr (.inr i)),fun r=>by funext i;exact eval_X _⟩

lemma YU : Vec (fun r=>y r.2.pair) :=
  ⟨fun i=>MvPolynomial.X (.inl (.inr i)),fun r=>by funext i;exact eval_X _⟩

lemma test {D E : Snapshot → V ℝ} (x : Vec D) (y : Vec E) (a : ℝ) (B : V ℝ)
    (v : ordinaryZeros S r) (u : ∀ b∈S,E b=side a B (D b)) :
    E r=side a B (D r) := by
  obtain ⟨p,e⟩:=x
  obtain ⟨q,w⟩:=y
  have b:Vec (fun r=>E r-side a B (D r)):=by
    refine ⟨q-((C a : CartesianRing) • p + (C ∘ B) ×₃ p),fun s=>?_⟩
    have d: eval (cartVars s) ∘ ((C ∘ B) ×₃ p)=B ×₃ D s:=by
      rw [map_cross,e]
      have h : eval (cartVars s) ∘ (C ∘ B)=B:=by funext j; simp
      rw [h]
    funext i
    simp only [Function.comp_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      map_sub,map_add,map_mul,eval_C,side]
    rw [show eval (cartVars s) (q i)=E s i from congrFun (w s) i,
      show eval (cartVars s) (p i)=D s i from congrFun (e s) i,show eval (cartVars s) (((C ∘ B) ×₃ p) i)=(B ×₃ D s) i from congrFun d i]
  exact sub_eq_zero.mp (b.transfer v fun _ i=>sub_eq_zero.mpr (u _ i))

theorem polynomial (f : Frame m k H a B S) : LineComplete.polynomial m S := by
  apply (PhaseWhole.equations f.physical).mpr
  intro r i v
  have d:=fun b (j:b∈S)=>(viewed (f.physical b j)).mp (f.recovers b j)
  have w:=(viewed (a:=a) (B:=B) i).mpr
    ⟨test PX YP a B v (fun b j=>(d b j).1),test PU YU a B v (fun b j=>(d b j).2)⟩
  exact w ▸ f.covers _ _ ((PX.cross PU).transfer v f.momentum)

end
end Three.ApsisView
