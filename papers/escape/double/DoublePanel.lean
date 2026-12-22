import DoubleAlong

/-! Concrete bases for five intercept differences and five response
readings. The first slot's x column fixes the common intercept. -/
namespace Three.DoublePanel
noncomputable section
open RealPhase (Point)
open ExitWave ExitPlane ExitColumn ExitTiltAxis DoubleRows DoubleFinite Outward.Example TailChart
variable {v b : Point} {h : Params → Track}

abbrev Five := Fin 5

def pick (v : Point) (i : Edge) : Observe :=
  (-ExitColumn.wt v 1 i*det m v)⁻¹ • testCol m v i

lemma select (p : Scalene v) (i j : Edge) :
    pick v i ((columns v).a j)=if i=j then 1 else 0 := by
  rw [pick,LinearMap.smul_apply,smul_eq_mul,DoubleFinite.columns,ExitKernel.table_a,at_drive]
  split
  · subst j
    exact inv_mul_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (weight_ne p one_ne_zero i)) (p.nonsing m))
  exact mul_zero _

lemma offset_value (p : Scalene v) (i : Edge) : pick v i (offset m v 1)= -1 := by
  have t : offset m v 1= -tri (columns v).a := by
    change _= -tri (drive m v 1)
    rw [total_drive,offset,neg_smul,neg_neg]
  rw [t,tri,map_neg,map_add,map_add,select p,select p,select p]
  cases i <;> simp

def observe (v : Point) : Bool → Five → Observe
  | false => ![pick v .y-pick v .x,pick v .z-pick v .x,-pick v .x,-pick v .x,-pick v .x]
  | true => ![0,0,pick v .x,pick v .y,pick v .z]

lemma cancel (p : Scalene v) (j : Five) :
    observe v true j (offset m v 1)+observe v false j (offset m v 1)=0 := by
  fin_cases j <;> simp [observe,offset_value p]

lemma rank (p : Scalene v) {K : Type} [Field K] (k : ℝ →+* K) (c : Five → K)
    (u : ∀ d e,(∑ j,c j*k (observe v d j ((columns v).a e)))=0) : ∀ j,c j=0 := by
  have a := u false .y
  have b := u false .z
  have d := u true .x
  have e := u true .y
  have f := u true .z
  simp [Five,Fin.sum_univ_succ,observe,select p] at a b d e f
  intro j
  fin_cases j <;> assumption

def unit (i j : Edge) : ℝ := if i=j then 1 else 0
def L : Five → Edge → ℝ := ![unit .x,unit .y,unit .z,0,0]
def B : Five → Edge → ℝ := ![0,0,0,unit .x-unit .z,unit .y-unit .z]

lemma closed (j : Five) : tri (B j)=0 := by fin_cases j <;> norm_num [B,tri,unit]

lemma basis {K : Type} [Field K] (k : ℝ →+* K) (c : Five → K)
    (u : ∀ e,(∑ j,c j*k (L j e))=0) (w : ∀ e,(∑ j,c j*k (B j e))=0) :
    ∀ j,c j=0 := by
  have a := u .x
  have b := u .y
  have d := u .z
  have e := w .x
  have f := w .y
  simp [Five,Fin.sum_univ_succ,L,B,unit] at a b d e f
  intro j
  fin_cases j <;> assumption

abbrev signal (v b : Point) (h : Params → Track) :=
  ExitAugment.Signal m 1 v b (offset m v 1) h

lemma single (p : Scalene v) (c : TailChart.Branch m v (offset m v 1) h) (b : Point) (j : Five) :
    ∃ X : ExitTable.Test ℝ, (∀ e f,X.Z e f=ExitTiltTests.mix (axial v b) (B j) e f) ∧
      signal v b h (DoubleRead.read (diagram v) X (L j)) := by
  by_cases w : B j=0
  · obtain ⟨T,t⟩ := DoubleLateral.choose p m (L j)
    exact ⟨DoubleRead.planar T,by simp [DoubleRead.planar,w,ExitTiltTests.mix],
      DoubleRead.lateral p c b 1 t⟩
  have z : L j=0 := by fin_cases j <;> simp [L,B] at w ⊢
  obtain ⟨T,t⟩ := DoubleRead.normal p c b 1 (B j) (closed j)
  rw [z]
  exact ⟨_,fun _ _ => rfl,t⟩

theorem panel (p : Scalene v) (c : TailChart.Branch m v (offset m v 1) h) (b : Point) :
    ∃ A : Panel Five v (axial v b), A.M=observe v ∧ ∀ j,signal v b h (high A j) := by
  choose X w t using single p c b
  let P : Probes Five (axial v b) := ⟨X,L,B,closed,w,basis⟩
  exact ⟨⟨P,observe v,rank p⟩,rfl,t⟩

abbrev correction (v b : Point) :=
  ExitFlight.change m 1 v b (TailChart.drive m 0 v (offset m v 1))

def limits (v b : Point) (h : Params → Track) (M N : Five → Observe) :=
  DoubleAlong.samples (fun d j s => observe v d j (correction v b s))
    (fun j s => M j (ExitResponse.C m 1 v b (offset m v 1) h s) +
      ExitPaired.normal v (N j) (ExitThird.K m 1 v b (offset m v 1) h s))

theorem fifteen (p : Scalene v) (w : DoubleBands.Bounds v) (c : TailChart.Branch m v (offset m v 1) h)
    (n : ExitTransverse.cut v b≠0) :
    ∃ M N : Five → Observe, ExitAlong.free (limits v b h M N) := by
  obtain ⟨A,a,y⟩ := panel p c b
  unfold signal ExitAugment.Signal at y
  choose M N u using y
  refine ⟨M,N,DoubleAlong.free A p w (ExitTiltAxis.sum p b) (nontrivial p n) ?_ u⟩
  intro d j
  rw [low,a]
  exact (ExitResponse.track p one_ne_zero c 1 b).rates (observe v d j) 0 0 0

end
end Three.DoublePanel
