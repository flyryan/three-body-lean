module

public import LineCurve.Paths
public import LineHinge.Physical

@[expose] public section
namespace LineHorizon
noncomputable section
open scoped Matrix Classical
open Four Tilt Horizon Beam LineGuard LineCurve RealPatch Set Filter MvPolynomial

variable {L : Tests} {W : Window (Example L)} {y : Fin 2 → ℝ} {Z : Entries}

def relevant (e : Example L) :=
  e.G.v=e.G.u+2 ∧ ¬LineCensus.PairedOrder (weights e.z)

/-- On the required branch use (v/2,v). Divert all other examples to
the line of second coordinate zero. The new centre is (3,6). -/
def read (e : Example L) : Fin 2 → ℝ :=
  ![e.G.v/2,if relevant e then e.G.v else 0]

lemma sign (k : ∀ p:Eqn, Safe p → aeval y p≠0) : y 1≠0 := by
  have h : Safe (X 1) := by
    refine ⟨X 1,1,(mul_one _).symm,?_,by rw [map_one];exact one_ne_zero⟩
    rw [residues,aeval_X]
    decide
  simpa only [aeval_X] using k _ h

lemma prepare (q : ∀ i,W.sends (fun e=>read e i) (y i)) (k : y 1≠0) :
    (∀ᶠ e in W.along.toFilter, relevant e) ∧
    W.sends (fun e=>e.G.u) (y 1-2) ∧ W.sends (fun e=>e.G.v) (y 1) ∧ y 0=y 1/2 := by
  have r : ∀ᶠ e in W.along.toFilter, relevant e := by
    filter_upwards [LineOpen.nonzero (q 1) k] with e h
    by_contra t
    exact h (by simp [read,t])
  have b : W.sends (fun e=>e.G.v) (y 1) :=
    (q 1).congr (r.mono fun e t=>by simp [read,t])
  exact ⟨r,(b.sub (LineOpen.num W 2)).congr
    (r.mono fun e t=>by rw [t.1,add_sub_cancel_right]),b,
    (q 0).matches (b.div (LineOpen.num W 2)) (fun _=>rfl)⟩

lemma asymmetric (r : ∀ᶠ e in W.along.toFilter, relevant e) (s : Taken W Z) :
    ¬LineCensus.PairedOrder (weights Z) := by
  rintro ⟨a,b⟩
  have u:=((s (.mass 0)).eq (s (.mass 3))).mp a
  have v:=((s (.mass 1)).eq (s (.mass 2))).mp b
  obtain ⟨e,d,k,l⟩:=(r.and (u.and v)).exists
  exact d.2 ⟨k,l⟩

lemma charts (d : 2<y 1-2) (v : y 0=y 1/2)
    (k : ∀ p:Eqn,Safe p → aeval y p≠0) :
    let G : LineChart.Frame := ⟨y 1-2,y 1,d,by linarith⟩
    LineEven.Chart G ∧ LineHinge.Ready G := by
  let H : LineChart.Frame := ⟨y 0,y 1,by linarith,by linarith⟩
  have u : ![H.u,H.v]=y := by funext i;fin_cases i <;> rfl
  obtain ⟨⟨A,c,a⟩,⟨B,t,b⟩⟩:=LineCurve.charts (G:=H) (by rw [u];exact k)
  refine ⟨⟨A,c,?_,a.y⟩,⟨B,t,?_,b.y⟩⟩
  · exact (a.y.sub (.nat 2)).val (by decide)
  rw [show (4:F)=6-2 by decide]
  exact b.y.sub (.nat 2)

end

end LineHorizon
