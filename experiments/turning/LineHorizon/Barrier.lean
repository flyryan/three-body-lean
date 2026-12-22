module

public import LineHorizon.Select

@[expose] public section
namespace LineHorizon
noncomputable section
open scoped Matrix Classical
open Four Tilt Horizon Beam LineGuard LineCurve RealPatch Set Filter MvPolynomial
open ExitTest ExitTest.Name
variable {L : Tests}

lemma conflict (f : Exact L) (W : Window (Example L)) (h : ∀ r∈roots L,W.present r)
    (y : Fin 2→ℝ) (j : ∀ i,W.sends (fun e=>read e i) (y i))
    (k : ∀ p:Eqn, Safe p → aeval y p≠0) : False := by
  obtain ⟨r,a,b,d⟩:=prepare j (sign k)
  have a₂:=sub_pos.mp ((a.sub (LineOpen.num W 2)).positive
    (h _ (.inr (.inl rfl))) (fun e=>sub_pos.mpr e.G.first))
  obtain ⟨l,g⟩:=charts a₂ d k
  choose Z q using fun i=>W.value (h (entries i) (.inl (.inl ⟨i,rfl⟩)))
  obtain ⟨p,w⟩:=taken_checks h q
  obtain ⟨I,x,v,s,_,t,n⟩:=(f _ _ _ p).mpr w
  exact asymmetric r q ((LineHinge.ordinary l g (by simp) s
    (taken_order q a b) (s.late.mono t)).resolve_left n)

def Restricts (p : Eqn) :=
  ∀ {u : ℝ} {m : Label→ℝ} {I : Set ℝ} {q v : ℝ → Four.Row Label ℝ}
      {U : Four.Row Label ℝ}, 2<u →
    Separate m I q v U → InOrder U u (u+2) →
    (∀ᶠ t in atTop,leanOn (q t)) → ¬Plane I q →
    ¬LineCensus.PairedOrder m → aeval ![(u+2)/2,u+2] p=0

/-- One equation works for all masses with at least one reflected
pair unequal, even when the two outside gaps agree identically. -/
theorem barrier : ∃ p : Eqn, Safe p ∧ Restricts p := by
  obtain ⟨c,d⟩:=ExitTest.exists_verified Label
  obtain ⟨p,k,h⟩:=LineCurve.select read Safe safe_mul LineCurve.unit
    (roots_finite (ExitTest.equations c)) (conflict (d.exact 0))
  refine ⟨p,k,?_⟩
  intro u m I q v U a s o r n b
  obtain ⟨B,b₀⟩:=s.constant
  have z:= (d.flat s b₀).mp r
  have w:=mt (rank_iff m U B).mp (mt (ExitTest.fixed_iff 0 s b₀).mpr n)
  have i:= (input_iff (m:=m) (u:=U) (b:=B) (data m U B)).mpr ⟨s.away,rfl⟩
  let G : LineChart.Frame := ⟨u,u+2,a,by linarith⟩
  let e : Example (ExitTest.equations c) :=
    ⟨G,by change 2≤u+2-u;linarith,data m U B,i,s.run.mass,o,z,w⟩
  have l : relevant e := ⟨rfl,b⟩
  have t : read e= ![(u+2)/2,u+2] := by unfold read;rw [ite_eq_left l]
  rw [←t]
  exact h e

end

end LineHorizon
