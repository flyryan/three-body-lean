module

public import Harbor.Arc

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable [Fintype ι]

structure Exterior (m : ι→ℝ) (I : Set ℝ) (q v : ℝ→Row ι ℝ) (u : Row ι ℝ) : Prop where
  run : Physical m I q v
  late : ∀ᶠ t in atTop,t∈I
  limit : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u)

def edge (q : ℝ→Row ι ℝ) (i j : ι) (t : ℝ) := q t j-q t i
def acc (m : ι→ℝ) (q : ℝ→Row ι ℝ) (t : ℝ) := force m (q t)

lemma on_force {Q : Row ι ℝ} (i : ι) (m : ι→ℝ) (h : perpendicular N Q) :
    N ⬝ᵥ force m Q i = 0 := by
  rw [force,dotProduct_sum]
  exact Finset.sum_eq_zero fun j _=>by rw [dotProduct_smul,h _ _,smul_zero]

variable (r : Exterior m I q v u)
include r

lemma Exterior.edge (i j : ι) :
    Arc q (Harbor.edge q i j) (Harbor.edge v i j) (Harbor.edge (acc m q) i j) where
  smooth := by
    filter_upwards [r.late] with s e
    exact (contDiffAt_pi.mp (r.run.smooth e).1 j).sub (contDiffAt_pi.mp (r.run.smooth e).1 i)
  law := by
    filter_upwards [r.late] with s e
    have a:=hasDerivAt_pi.mp (r.run.first s e)
    have b:=hasDerivAt_pi.mp (r.run.second s e)
    exact ⟨(a j).sub (a i),(b j).sub (b i)⟩
  tangent := by
    refine Eventually.of_forall fun s n p=>⟨p j i,?_⟩
    rw [Harbor.edge,acc,dotProduct_sub,on_force j m p,on_force i m p,sub_zero]

lemma Exterior.moving (o : ι) (p : ¬ Plane I q)
    (s : ∀ᶠ t in atTop, ContDiffAt ℝ ∞ n t)
    (a : ∀ᶠ t in atTop, perpendicular (n t) (q t))
    (z : ∀ᶠ t in atTop,n t≠0) :
    ∀ᶠ t in atTop,n t ⨯₃ deriv n t≠0 := by
  have g := eventually_all.mpr fun i=>(r.edge o i).read s a
  filter_upwards [r.late,z,a,g] with t e j k f
  intro w
  obtain ⟨b,bb⟩:=parallel j w
  apply p
  refine r.run.plane e (i:=o) j (fun i=>k i o) ?_
  intro i
  have h := (show Admits (n t) (deriv n t) (deriv (deriv n) t) (deriv (deriv (deriv n)) t)
    _ _ _ from f i).2.2.1
  rw [bb,smul_dotProduct,Harbor.edge,k i o,smul_zero,zero_add] at h
  exact h

end Harbor
