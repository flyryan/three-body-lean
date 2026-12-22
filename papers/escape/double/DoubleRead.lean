import DoublePolar

/-! The extra columns are readings of the physical second response.
The two existing normal columns are the zero-lateral special case. -/
namespace Three.DoubleRead
noncomputable section
open ExitAlphabet ExitTable ExitPolar DoublePolar ExitWave
open RealPhase ExitPlane ExitCycle ExitSpinPlane ExitTiltLine ExitTiltEntry
open ExitTiltRead ExitSpinWeights TailChart Filter

def entry (P : Diagram) (X : Test ℝ) (L : Edge → ℝ) (e f : Edge) : Expr :=
  let C := MvPolynomial.C (σ:=Slot) (R:=ℝ)
  C (P.wt e f) * both (C (P.h e)) (C (P.h f)) (C (P.dot e f)) (C (P.area e f))
    (C (X.u e)) (C (X.u f)) (C (X.x e)) (C (X.x f))
    (C (X.Z e f/(P.h e*P.h f))) (C (L e)) (C (L f)) (face e) (face f)

def six {A : Type} [Add A] (F : Edge → Edge → A) :=
  F .z .z+F .x .x+F .y .y+(F .x .y+(F .x .z+F .y .z))

def read (P : Diagram) (X : Test ℝ) (L : Edge → ℝ) := six (entry P X L)

lemma old (P : Diagram) (X : Test ℝ) : read P X 0 = P.read X .z .x .y := by
  have h : entry P X 0=P.entry X := by
    ext e f : 2
    simp only [entry,Pi.zero_apply,map_zero,DoublePolar.normal,Diagram.entry,form]
  rw [read,h]
  rfl

lemma run_entry {E : Type} [Field E] (P : Diagram) (X : Test ℝ) (L : Edge → ℝ)
    (k : ℝ →+* E) (s : E) (r : Edge → E) (e f : Edge) :
    run k s r P.pos (entry P X L e f) =
      k (P.wt e f)*both (k (P.h e)) (k (P.h f)) (k (P.dot e f)) (k (P.area e f))
        (k (X.u e)) (k (X.u f)) (k (X.x e)) (k (X.x f))
        (k (X.Z e f/(P.h e*P.h f))) (k (L e)) (k (L f))
        (slots (input k s r P.pos) e) (slots (input k s r P.pos) f) := by
  simp only [entry,both,ExitPolar.pair,ExitPolar.side,addend,map_mul,map_add,map_neg,
    map_sub,map_pow,face,run_X,run_C,slots]

def planar (T : Edge → ℝ) : Test ℝ := ⟨T,0,0⟩

variable {v : Point} {m : Data} {h : Params → Track} {T L : Edge → ℝ}

lemma evaluate (p : Scalene v) (m : Data) (g s : ℝ) (T L : Edge → ℝ) (i j : Edge) :
    let q := offset m v 1
    let w := ExitLine.line s v q
    atTime v q s (entry (ExitSpinWeights.chart m v g) (planar T) L i j) =
      pref m v g i j*(DoubleLateral.directed m v w T L i j+
        DoubleLateral.directed m v w T L j i) := by
  dsimp only
  change run ExitAlong.idR s _ (ExitSpinWeights.chart m v g).pos _ = _
  rw [run_entry]
  simp only [ExitSpinWeights.chart,planar,Pi.zero_apply,zero_div,input_eq p,
    ExitAlong.idR,RingHom.id_apply,DoublePolar.planar]
  have r := DoubleLateral.entry p m (ExitLine.line s v (offset m v 1)) T L j i
  rw [mul_comm (alt m v j),show dot v j i=dot v i j from dot_comm _ _,anti v i j] at r
  rw [←DoubleLateral.entry p,←r,←mul_add,←mul_assoc,div_mul_cancel₀ _
    (mul_ne_zero (live p m i) (live p m j))]

lemma total (p : Scalene v) (m : Data) (g s : ℝ) (T L : Edge → ℝ) :
    atTime v (offset m v 1) s (read (ExitSpinWeights.chart m v g) (planar T) L) =
      tri fun i => tri fun j => kernel m v g i j*
        DoubleLateral.directed m v (ExitLine.line s v (offset m v 1)) T L i j := by
  simp only [read,six,map_add]
  exact nine (e:=.x) (f:=.y) (l:=.z) (by decide) (by decide) (by decide)
    (kernel m v g) _ (ExitSpinWeights.symm m v g)
    (fun i j => atTime v (offset m v 1) s
      (entry (ExitSpinWeights.chart m v g) (planar T) L i j)) (evaluate p m g s T L)

theorem lateral (p : Scalene v) (c : TailChart.Branch m v (offset m v 1) h)
    (b : Point) (g : ℝ) (t : tri (DoubleLateral.move m v T L)=0) :
    ExitAugment.Signal m g v b (offset m v 1) h
      (read (ExitSpinWeights.chart m v g) (planar T) L) := by
  refine ⟨probe m (DoubleLateral.move m v T L),0,?_⟩
  filter_upwards [ExitResponse.change_rate p one_ne_zero c g b,
    ExitFamily.first_rate p one_ne_zero c g b] with u i j
  rw [ExitFamily.integrand,j,ExitFamily.X_zero] at i
  have r := ExitAngle.read i (probe m (DoubleLateral.move m v T L))
  rw [DoubleLateral.sum p (line_frame p m u) t,←total p m g u T L] at r
  simp only [LinearMap.zero_apply,add_zero]
  exact r

theorem normal (p : Scalene v) (c : TailChart.Branch m v (offset m v 1) h)
    (b : Point) (g : ℝ) (B : Edge → ℝ) (n : tri B=0) :
    ∃ T, ExitAugment.Signal m g v b (offset m v 1) h
      (read (ExitSpinWeights.chart m v g)
        (ExitTiltTests.table v (ExitTiltAxis.axial v b) B T) 0) := by
  obtain ⟨T,t,_⟩ := ExitTiltTesters.choice p m (ExitTiltAxis.axial v b) B n
  refine ⟨T,?_⟩
  rw [old]
  exact ExitTiltRank.measure p c b g n t (by decide) (by decide) (by decide)

end
end Three.DoubleRead
