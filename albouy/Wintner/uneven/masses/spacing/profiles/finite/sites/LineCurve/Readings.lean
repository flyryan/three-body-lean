module

public import LineCurve.Covers
public import ExitTest.Result
public import LineOpen.Graph

@[expose] public section
namespace LineCurve
noncomputable section
open scoped Matrix Classical
open RealPatch Set Filter MvPolynomial
open Four Tilt Horizon Beam LineGuard ExitTest ExitTest.Name


abbrev Entries := ExitTest.Name Label→ℝ
def weights (z : Entries) : Label→ℝ := fun i=>z (.mass i)
def tips (z : Entries) : Four.Row Label ℝ := fun i k=>z (.U i k)
def offsets (z : Entries) : Four.Row Label ℝ := fun i k=>z (.Y i k)

abbrev Tests := List (ExitTest.Algebraic Label)

structure Example (L : Tests) where
  G : LineChart.Frame
  gap : 2≤G.v-G.u
  z : Entries
  valid : Input (weights z) (tips z) (offsets z) z
  positive : ∀ i,0<weights z i
  lines : InOrder (tips z) G.u G.v
  vanishing : zeros L z
  rank : aeval z (rankTest Label)≠0

variable {L : Tests}

def obs (e : Example L) : Fin 2→ℝ := ![e.G.u,e.G.v]
def entries (i : ExitTest.Name Label) : Example L→ℝ := fun e=>e.z i

/-- Extra square roots retain the signs needed by the physical force
and ordering. There is no order assumption on a field evaluation. -/
def roots (L : Tests) : Set (Example L→ℝ) :=
  Set.range entries ∪ Set.range (fun (i:ExitTest.Name Label) e=>√(e.z i)) ∪
  {fun e=>√(e.G.u-2), fun e=>√(e.G.v-e.G.u), fun e=>√((e.G.v-e.G.u)-2)}

lemma roots_finite (L : Tests) : (roots L).Finite :=
  ((finite_range _).union (finite_range _)).union
    (((finite_singleton _).insert _).insert _)

variable {W : Window (Example L)} {z : Entries}
def Taken (W : Window (Example L)) (z : Entries) :=
  ∀ i, W.sends (entries i) (z i)

lemma Taken.gap (s : Taken W z) {i j : Label} :
    W.sends (fun e=> (tips e.z j-tips e.z i) ⬝ᵥ (tips e.z j-tips e.z i))
      ((tips z j-tips z i) ⬝ᵥ (tips z j-tips z i)) := by
  unfold dotProduct
  apply Window.sends.sum
  intro k
  have t:=(s (.U j k)).sub (s (.U i k))
  exact t.mul t

lemma taken_input (h : ∀ f∈roots L,W.present f) (s : Taken W z) :
    Input (weights z) (tips z) (offsets z) z := by
  refine ⟨(s .time).matches W.zero (fun e=>e.valid.clock),fun _=>rfl,fun _ _=>rfl,
    fun _ _=>rfl,fun i k=>(s (.W i k)).matches W.zero (fun e=>e.valid.zero i k),
    fun i=>(s (.R i i)).matches W.zero (fun e=>e.valid.diagonal i),?_⟩
  intro i j d
  have r:=s (.R i j)
  exact ⟨r.positive (h _ (.inl (.inr ⟨.R i j,rfl⟩))) (fun e=>(e.valid.gap i j d).1),
    ((r.pow 2).mul (s.gap (i:=i) (j:=j))).matches W.one (fun e=>(e.valid.gap i j d).2)⟩

lemma taken_checks (h : ∀ f∈roots L,W.present f) (s : Taken W z) :
    (∀ i,0<weights z i) ∧ Feasible L (weights z) (tips z) (offsets z) := by
  have p (i : Label) := (s (.mass i)).positive
    (h _ (.inl (.inr ⟨.mass i,rfl⟩))) (fun e=>e.positive i)
  have t := Window.sends.test (x:=fun (e:Example L)=>e.z) (y:=z) s
  exact ⟨p,_,taken_input h s,fun q j=>(t q).matches W.zero (fun e=>e.vanishing q j),
    (t _).nz (fun e=>e.rank)⟩

end

end LineCurve
