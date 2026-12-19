module

public import Chords.History
public import Four.Launch

/-! Launch any allowed list in the xy plane with vertical speed equal to the second coordinate. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


def start (x y : ι→ℝ) : Row ι ℝ := fun i => ![x i,y i,0]
def speed (y : ι→ℝ) : Row ι ℝ := fun i => ![0,0,y i]

namespace Design
variable (p : Design m x y a b c)
include p

theorem distinct : Apart (start x y) := by
  intro i j e h
  exact e (p.unique (congrFun h 0) (congrFun h 1))

theorem wide : Wide (start x y) := by
  refine ⟨b,a,c,fun h => ?_⟩
  obtain ⟨ax,ay,bx,by0,cx,cy⟩ := p.normalized
  have g := congrFun h 2
  norm_num [cross_apply,start,ax,ay,bx,by0,cx,cy] at g

theorem beginning : Model (start x y) a b c x y ∧ Model (speed y) a b c x y := by
  obtain ⟨ax,ay,bx,by0,cx,cy⟩ := p.normalized
  constructor <;> intro i <;> ext j <;> fin_cases j <;>
    simp [start,speed,ax,ay,bx,by0,cx,cy]

variable [Fintype ι] {G : ℝ}

theorem moving (s : Four.Physical (fun i => G*m i) I q v) (t : (0:ℝ)∈I)
    (X : q 0=start x y) (Y : v 0=speed y) : ¬ Plane I q := by
  rintro h
  obtain ⟨n,nn,w⟩ := h.vel s t
  obtain ⟨ax,ay,bx,by0,cx,cy⟩ := p.normalized
  have A := (w a b).1
  have B := w c b
  rw [X] at A
  rw [X,Y] at B
  simp [start,speed,ax,ay,bx,by0,cx,cy] at A B
  apply nn
  ext r
  fin_cases r
  · exact A
  · exact B.1
  exact B.2

theorem realize (hG : 0<G) (hm : ∀ i,0<m i) :
    ∃ I q v, (0:ℝ) ∈ I ∧ Four.Physical (fun i => G*m i) I q v ∧
      q 0=start x y ∧ v 0=speed y ∧ ¬Plane I q ∧
      ∀ t∈I,Wide (q t) ∧ Model (q t) a b c x y ∧ Model (v t) a b c x y := by
  obtain ⟨I,q,v,t,s,X,Y,w⟩ := launch (m:=fun i => G*m i)
    (fun i => mul_pos hG (hm i)) _ (speed y) p.distinct p.wide
  have g := (p.scale G).propagate s t (X.symm ▸ p.beginning.1) (Y.symm ▸ p.beginning.2)
  exact ⟨I,q,v,t,s,X,Y,p.moving s t X Y,fun i h => ⟨w _ h,g _ h⟩⟩

end Design
end Chords
