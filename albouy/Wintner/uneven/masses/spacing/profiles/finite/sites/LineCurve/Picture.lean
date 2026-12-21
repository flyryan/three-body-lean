module

public import LineCurve.Readings

@[expose] public section
namespace LineCurve
noncomputable section
open scoped Matrix Classical
open RealPatch Set Filter MvPolynomial
open Four Tilt Horizon Beam LineGuard ExitTest ExitTest.Name


variable {L : Tests} {W : Window (Example L)} {u v : ℝ} {z : Entries}

lemma taken_order (s : Taken W z) (a : W.sends (fun e=>e.G.u) u)
    (b : W.sends (fun e=>e.G.v) v) : InOrder (tips z) u v := by
  intro i
  have t:=LineOpen.Vals.site a b i
  funext k
  have r (j : Label) := (s (.U j k)).sub (s (.U 0 k))
  apply (r i).matches ((t.div (LineOpen.num W 2)).mul (r 1))
  intro e
  exact congrFun (e.lines i) k

def Exact (L : Tests) :=
  ∀ (m : Label→ℝ) (u b : Four.Row Label ℝ), (∀ i,0<m i) →
    (Realized m u b ↔ Feasible L m u b)

lemma contradiction_at (f : Exact L) (e : Example L)
    (a : LineSite.Chart e.G) (b : LineFold.Chart e.G) : False := by
  obtain ⟨T,q,w,s,_,g,y⟩:=(f _ _ _ e.positive).mpr ⟨_,e.valid,e.vanishing,e.rank⟩
  exact y (LineAdapt.ordinary a b e.gap s e.lines (s.late.mono g))

lemma taken_false (f : Exact L) (h : ∀ r∈roots L,W.present r)
    (a : W.sends (fun e=>e.G.u) u) (b : W.sends (fun e=>e.G.v) v)
    (k : ∀ p:Eqn, Safe p → aeval ![u,v] p≠0) : False := by
  have d := (a.sub (LineOpen.num W 2)).positive
    (h _ (.inr (.inl rfl))) (fun e=>sub_pos.mpr e.G.first)
  have r := (b.sub a).positive
    (h _ (.inr (.inr (.inl rfl)))) (fun e=>sub_pos.mpr e.G.last)
  have j := ((b.sub a).sub (LineOpen.num W 2)).nonnegative
    (h _ (.inr (.inr (.inr rfl)))) (fun e=>sub_nonneg.mpr e.gap)
  let G : LineChart.Frame := ⟨u,v,sub_pos.mp d,sub_pos.mp r⟩
  choose Z q using fun i=>W.value (h (entries i) (.inl (.inl ⟨i,rfl⟩)))
  obtain ⟨p,t,hd,m,n⟩:=taken_checks h q
  have e₁ := ((input_iff t).mp hd).2
  have e₂ := ((input_iff Z).mp (taken_input h q)).2
  have eq:Z=t:=e₂.trans e₁.symm
  let e : Example L := ⟨G,sub_nonneg.mp j,Z,taken_input h q,p,taken_order q a b,
    by rw [eq];exact m,by rw [eq];exact n⟩
  have o:=charts (G:=G) k
  exact contradiction_at f e o.1 o.2

theorem covering (f : Exact L) :
    ∃ z : Eqn, Safe z ∧ ∀ e : Example L, aeval (obs e) z=0 := by
  apply select obs Safe safe_mul unit (roots_finite L)
  intro W h y q k
  have d : ![y 0,y 1]=y := by funext i;fin_cases i <;> rfl
  exact taken_false f h (q 0) (q 1) (by rw [d];exact k)

end

end LineCurve
