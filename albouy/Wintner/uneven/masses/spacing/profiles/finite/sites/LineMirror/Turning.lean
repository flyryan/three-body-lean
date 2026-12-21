module

public import LineCurve.Around
public import LineFibre.Dichotomy

@[expose] public section
namespace LineMirror
noncomputable section
open scoped Matrix Classical
open Four Horizon Beam LineGuard LineCurve Set Filter Topology


/-- The limiting sites are labeled in order. The first gap is two. -/
def TurningAt (m : Label→ℝ) (u v : ℝ) :=
  ∃ (I : Set ℝ) (q w : ℝ→Row Label ℝ) (U : Row Label ℝ),
    Separate m I q w U ∧ InOrder U u v ∧ (∀ᶠ t in atTop, leanOn (q t)) ∧ ¬Plane I q

def Possible (u v : ℝ) :=
  2<u ∧ u+2≤v ∧ ∃ m, TurningAt m u v

lemma realize {u : ℝ} (h : 2<u) {m : Label→ℝ} (a : ∀ i,0<m i)
    (p : m 0=m 3 ∧ m 1=m 2) : TurningAt m u (u+2) := by
  obtain ⟨w,t,s,y,g⟩:=LineFibre.spread (π:=Equiv.refl Label) one_pos a p h
  simp only [one_mul] at s
  refine ⟨_,_,_,_,s,?_,s.late.mono y,g⟩
  intro i
  change Chords.speed (sites u (u+2)) i-Chords.speed (sites u (u+2)) 0=_
  funext j
  fin_cases j <;> simp [LineFibre.rowOf,Chords.speed,sites]

theorem possible {u : ℝ} (h : 2<u) : Possible u (u+2) :=
  ⟨h,le_rfl,fun _=>1,realize h (fun _=>one_pos) ⟨rfl,rfl⟩⟩

lemma restricted {u v : ℝ} (a : Possible u v) {p : Eqn} (k : Barrier p) :
    MvPolynomial.aeval ![u,v] p=0 := by
  obtain ⟨e,g,m,I,q,w,U,h,s,z,n⟩:=a
  let G : LineChart.Frame:=⟨u,v,e,by linarith⟩
  exact k (G:=G) (show 2≤v-u by linarith) h s z n

end

end LineMirror
