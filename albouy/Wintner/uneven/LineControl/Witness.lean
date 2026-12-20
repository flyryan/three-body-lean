module

public import LinePack.Physical
public import LinePack.Sample
public import Outbound.Separate
public import Beam.Launch

@[expose] public section
noncomputable section
namespace LineControl
open LinePack
open LineGuard Four Tilt Beam Horizon Set Filter Topology
open scoped Matrix Classical
variable {m : Label→ℝ} {q v : ℝ→Row Label ℝ} {u : Row Label ℝ} {I : Set ℝ}
  {X : Vec ℝ} {G : ℝ}

def shift (X : Vec ℝ) : Row Label ℝ := fun i => ![(X i)^2,0,0]

def minor (r : Row Label ℝ) (i j k : Label) : ℝ :=
  (r i 0-r k 0)*(r j 2-r k 2) - (r j 0-r k 0)*(r i 2-r k 2)

lemma side_limit (s : Gives m q (Chords.speed X) (shift X)) (i : Label) :
    Tendsto (fun t=>q t i 0) atTop (𝓝 ((X i)^2)) := by
  have h : force m (Chords.speed X) i 0 = 0 := by
    simp [force,Finset.sum_apply,Chords.speed]
  simpa [h,Chords.speed,shift] using s i 0

lemma rate_limit (s : Separate m I q v (Chords.speed X)) (i : Label) :
    Tendsto (fun t=>t⁻¹*q t i 2) atTop (𝓝 (X i)) := by
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp s.limit i) 2

lemma minor_limit (s : Separate m I q v (Chords.speed X))
    (b : Gives m q (Chords.speed X) (shift X)) (i j k : Label) :
    Tendsto (fun t=>t⁻¹*minor (q t) i j k) atTop (𝓝 ((X i-X k)*(X j-X k)*(X i-X j))) := by
  have h := (((side_limit b i).sub (side_limit b k)).mul
    ((rate_limit s j).sub (rate_limit s k))).sub
      (((side_limit b j).sub (side_limit b k)).mul ((rate_limit s i).sub (rate_limit s k)))
  rw [show (X i-X k)*(X j-X k)*(X i-X j) =
    ((X i)^2-(X k)^2)*(X j-X k)-((X j)^2-(X k)^2)*(X i-X k) by ring]
  exact h.congr fun t => by simp only [minor]; ring

def openTriangles (r : Row Label ℝ) : Prop :=
  ∀ i j k,i ≠ j → i ≠ k → j ≠ k → minor r i j k ≠ 0

lemma triangles (d : Function.Injective X) (s : Separate m I q v (Chords.speed X))
    (b : Gives m q (Chords.speed X) (shift X)) : ∀ᶠ t in atTop, openTriangles (q t) := by
  refine eventually_all.mpr fun i=> eventually_all.mpr fun j=>eventually_all.mpr fun k=>?_
  by_cases a : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · have e := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (d.ne a.2.1))
      (sub_ne_zero.mpr (d.ne a.2.2))) (sub_ne_zero.mpr (d.ne a.1))
    filter_upwards [(minor_limit s b i j k).eventually_ne e] with t y _ _ _ h
    exact y (by simp [h])
  exact .of_forall fun _ x y z=> (a ⟨x,y,z⟩).elim

/-- Any four distinct scalar speeds and any positive masses occur with
a fixed orientation and every triangle nonstraight for all sufficiently late times. -/
theorem witness (g : 0<G) (p : ∀ i,0<m i) (d : Function.Injective X) :
    ∃ T q v, Separate (fun i=>G*m i) (Ioi T) q v (Chords.speed X) ∧
      Plane (Ioi T) q ∧ (∀ᶠ t in atTop, openTriangles (q t)) := by
  obtain ⟨T,r,w,s,b⟩:=Outbound.prescribe (fun i=>mul_pos g (p i)) (away_speed d) (shift X)
  refine ⟨T,r,w,s,s.plane b 0 ![0,1,0] (fun h=>one_ne_zero (congrFun h 1)) ?_ ?_,
    triangles d s b⟩
  · intro i j; simp [Chords.speed,dotProduct,Fin.sum_univ_succ]
  · intro i j; simp [shift,dotProduct,Fin.sum_univ_succ]

end LineControl
