import ExitViewRank

/-! A sufficient condition for four independent real functions including the clock. -/
namespace Three.ExitView
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {p : ListData} {L M N : Observe} {u e f : Edge}
  {G C : ℝ → Point} {r : ℝ → Edge → ℝ} {a : Edge → ℝ}


open ExitAlong ExitLine ExitPlane

def triple (L M N : Observe) (G C : ℝ → Point) (s : ℝ) : Fin 3 → ℝ :=
  ![L (G s),M (C s),N (C s)]

def impulse (p : ListData) (r : ℝ → Edge → ℝ) (a : Edge → ℝ) (s : ℝ) :=
  step p (input idR s (r s) a)

def response (p : ListData) (r : ℝ → Edge → ℝ) (a : Edge → ℝ) (s : ℝ) :=
  -change p (input idR s (r s) a) (impulse p r a s)

def tracks (p : ListData) (r : ℝ → Edge → ℝ) (a : Edge → ℝ) (G C : ℝ → Point) :=
  ∀ t : Observe,
  ExitGerm.along (fun s=>t (G s)) (fun s=>t (impulse p r a s)) ∧
  ExitGerm.along (fun s=>t (C s)) (fun s=>t (response p r a s))

lemma tracks.rates (h : tracks p r a G C) (L M N : Observe) :
    ExitAlong.rates r a (test p L M N) (triple L M N G C) := by
  intro i
  fin_cases i
  · simpa [test,triple,read_first,impulse] using (h L).1
  · simpa [test,triple,read_second,response,impulse] using (h M).2
  · simpa [test,triple,read_second,response,impulse] using (h N).2

theorem free (h : Scalene v) (m : Data) (d₀ : δ≠0)
    (o : isolated l (center v (offset m v δ)))
    (r : l≠e) (t : l≠f) (y : e≠f)
    (a : L (p.a l)≠0) (b : picks p l M) (c : total p l M ≠0)
    (d : picks p e N) (z : N (p.d e (p.a f)) ≠0)
    (g : tracks p (radius v (offset m v δ)) (center v (offset m v δ)) G C) :
    ExitAlong.free (triple L M N G C) :=
  ExitAlong.scalene h m d₀ o (rank r t y a b c d z) (g.rates L M N)

end
end Three.ExitView
