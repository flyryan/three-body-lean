import DoubleClock

/-! Project first and second readings in one slot. Only the ordered
entry containing both selected edges survives the two differences. -/
namespace Three.DoubleProject
noncomputable section
open ExitLift ExitTable ExitTrace ExitAlphabet DoubleClock DoubleRead ExitWave
variable {E K R : Type} [Field E] [Field K] [Field R] [Algebra R E]
  {i : K →+* E} {k : ℝ →+* K} {D : E → E} {s : E} {P : Diagram}
  {r : Bool → Edge → E} {d : Bool} {e f : Edge}

def diff (σ : E ≃ₐ[R] E) : E →+ E where
  toFun x := x-σ x
  map_zero' := by simp
  map_add' x y := by rw [map_add];abel

lemma scale (p : ExitGauge.Frame R i D s) (σ : E ≃ₐ[R] E) (c : K) (x : E) :
    diff σ (i c*x)=i c*diff σ x := by
  change i c*x-σ (i c*x)=i c*(x-σ x)
  rw [map_mul,DoubleClock.fixed p,mul_sub]

lemma exact_diff [FiniteDimensional R E] [CharZero E] (p : ExitGauge.Frame R i D s)
    (σ : E ≃ₐ[R] E) {x : E} (z : made D x) : made D (diff σ x) := by
  obtain ⟨_,a,b⟩ := p.base
  exact z.sub p.law (z.move b a p.law p.step p.fix σ)

def alt (e f : Edge) (u : Edge → E) (F : (Edge → E) → E) :=
  F u - F (turn e u) - F (turn f u) + F (turn e (turn f u))

lemma here (p : ExitGauge.Frame R i D s) (a : Switch R r d e) (b : Switch R r d f)
    (k : ℝ →+* K) (z : Edge → ℝ) (X : Expr) :
    diff b.σ (diff a.σ (run (i.comp k) (i (k (rate d))*s) (r d) z X)) =
    alt e f (r d) (fun u => run (i.comp k) (i (k (rate d))*s) u z X) := by
  have w : b.σ ∘ turn e (r d)=turn e (turn f (r d)) := by
    rw [←b.here]
    funext j
    simp [turn,apply_ite b.σ]
  simp only [diff,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sub,run_move p,a.here,b.here,w,alt]
  abel

lemma away (p : ExitGauge.Frame R i D s) (a : Switch R r d e)
    (k : ℝ →+* K) (z : Edge → ℝ) (X : Expr) :
    diff a.σ (run (i.comp k) (i (k (rate (!d)))*s) (r (!d)) z X)=0 := by
  simp only [diff,AddMonoidHom.coe_mk,ZeroHom.coe_mk,run_move p,a.away,sub_self]

lemma choose (F : Edge → Edge → E → E → E) (u : Edge → E) (o : DoublePair.Ordered e f) :
    alt e f u (fun w => six (fun j l => F j l (w j) (w l))) =
    F e f (u e) (u f)-F e f (-u e) (u f)-F e f (u e) (-u f)+F e f (-u e) (-u f) := by
  cases o <;> simp [alt,six,turn] <;> abel

def lift (k : ℝ →+* K) (X : Test ℝ) : Test K :=
  ⟨k ∘ X.u,k ∘ X.x,fun e f => k (X.Z e f)⟩

lemma project (q : Roots (i.comp k) s (r d) P.pos P.heights)
    (X : Test ℝ) (L : Edge → ℝ) (o : DoublePair.Ordered e f) :
    alt e f (r d) (fun w => run (i.comp k) s w P.pos (read P X L)) =
    4*DoublePair.term P k i s (r d) (lift k X) (k ∘ L) e f := by
  let j := i.comp k
  let F (a b : Edge) (y z : E) := j (P.wt a b) *
    DoublePolar.atRoots (j (P.h a)) (j (P.h b)) (j (P.step a b)) (j (P.dot a b))
      (j (P.area a b)) (j (X.u a)) (j (X.u b)) (j (X.x a)) (j (X.x b))
      (j (X.Z a b/(P.h a*P.h b))) (j (L a)) (j (L b)) (s+j (P.pos a)) y z
  have H (w : Edge → E) (a b : Edge) :
      run j s w P.pos (entry P X L a b) = F a b (w a) (w b) := by
    simp only [run_entry,ExitPolar.from_input,F,DoublePolar.atRoots,j,RingHom.comp_apply]
    rw [advance P i k s a b]
  have eq (w : Edge → E) : run j s w P.pos (read P X L) =
      six (fun a b => F a b (w a) (w b)) := by simp only [DoubleRead.read,six,map_add,H]
  change alt e f (r d) (fun w => run j s w P.pos (read P X L))=_
  simp_rw [eq]
  rw [choose F _ o]
  have y := ExitTable.square q f
  rw [advance P i k s e f] at y
  dsimp only [F,j,RingHom.comp_apply]
  rw [←mul_sub,←mul_sub,←mul_add,DoublePolar.character _ _ _ _ _ _ _ _ _ _ _ _ _
    (q.live e) (q.live f) (ExitTable.square q e) y,mul_left_comm]
  simp only [DoublePair.term,lift,Function.comp_apply,Test.mix,map_div₀]

lemma first_zero (j : ℝ →+* E) (s : E) (u : Edge → E) (z : Edge → ℝ)
    (A : ListData) (M : Observe) (o : DoublePair.Ordered e f) :
    alt e f u (fun w => run j s w z (first A M))=0 := by
  cases o <;> simp [alt,ExitWave.first,tri,run_X,run_C,input,turn] <;> abel

end
end Three.DoubleProject
