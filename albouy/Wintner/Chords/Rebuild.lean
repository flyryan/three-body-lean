module

public import Chords.Invariance
public import Chords.Reflect

/-! The chart projection on positions and velocities. Its image is invariant once accelerations respect the same frame. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


variable [Fintype ι] {X : Row ι ℝ}

def draw (a b c : ι) (x y : ι→ℝ) : Row ι ℝ →L[ℝ] Row ι ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun X i => X b+x i • (X a-X b)+y i • (X c-X b)
       map_add' := by intros;funext i;simp only [Pi.add_apply];module
       map_smul' := by intros;funext i;simp only [Pi.smul_apply,RingHom.id_apply];module } : Row ι ℝ →ₗ[ℝ] Row ι ℝ)

theorem draw_apply (X : Row ι ℝ) (i) :
    draw a b c x y X i = X b+x i • (X a-X b)+y i • (X c-X b) := rfl

theorem draw_iff : draw a b c x y X=X ↔ Model X a b c x y := by
  constructor
  · intro h i
    have g := congrFun h i
    rw [draw_apply] at g
    exact (sub_eq_iff_eq_add.mpr (g.symm.trans (by abel)))
  intro h
  funext i
  rw [draw_apply,eq_comm,(sub_eq_iff_eq_add.mp (h i))]
  abel

theorem Design.project (p : Design m x y a b c) (X : Row ι ℝ) :
    Model (draw a b c x y X) a b c x y := by
  obtain ⟨ax,ay,bx,by0,cx,cy⟩ := p.normalized
  intro i
  simp only [draw_apply,ax,ay,bx,by0,cx,cy,one_smul,zero_smul]
  module

theorem Design.keep (p : Design m x y a b c)
    (cl : ∀ X,Model X a b c x y → Model (force m X) a b c x y)
    (s : Four.Physical m I q v) (hu : u ∈ I)
    (hq : Model (q u) a b c x y) (hv : Model (v u) a b c x y) :
    ∀ t∈I,Model (q t) a b c x y ∧ Model (v t) a b c x y := by
  let A := draw a b c x y
  have g := invariant (F:=Four.motion m) (z:=fun t => (q t,v t))
    (A.prodMap A) s.open_time s.interval
    (fun t h => (s.first _ h).prodMk (s.second _ h))
    (fun _ h => Four.law m (s.apart _ h))
    (fun z => Prod.ext (draw_iff.mpr (p.project z.2))
      (draw_iff.mpr (cl _ (p.project z.1)))) hu
    (Prod.ext (draw_iff.mpr hq) (draw_iff.mpr hv))
  exact fun t h => ⟨draw_iff.mp (congrArg Prod.fst (g t h)),
    draw_iff.mp (congrArg Prod.snd (g t h))⟩

end Chords
