module

public import Chords.Frame
public import Chords.Descend
public import Four.Degenerate

/-! Returning a model at the same instant, for positions and velocities. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


variable {C : Clock} {X Y : Row ι C.FieldAt}

theorem read_model (r : Rows C q X)
    (p : ∀ᶠ t in 𝓝 C.instant,Model (q t) a b c x y) :
    Model X a b c (C.embed ∘ x) (C.embed ∘ y) := by
  intro i
  have A := (r i).sub (r b)
  have B := (((r a).sub (r b)).scale (C.reads_real (x i))).add
    (((r c).sub (r b)).scale (C.reads_real (y i)))
  funext j
  exact ((A j).eq (B j)).mpr ((p.filter_mono C.near).mono fun _ h => congrFun (h i) j)

theorem eval_model (r : Rows C q X) (h : ContinuousAt q C.instant)
    (p : Model X a b c (C.embed ∘ x) (C.embed ∘ y)) :
    Model (q C.instant) a b c x y := by
  intro i
  have B := (((r a).sub (r b)).scale (C.reads_real (x i))).add
    (((r c).sub (r b)).scale (C.reads_real (y i)))
  have g := continuousAt_pi.mp h
  exact ((r i).sub (r b)).eq_at B (p i) ((g i).sub (g b))
    ((((g a).sub (g b)).const_smul (x i)).add (((g c).sub (g b)).const_smul (y i)))

variable [Fintype ι]

theorem instant (p : Four.Physical m I q v) (N : 3 < Fintype.card ι) (ht : u ∈ I)
    (h : Tipped (q u) (v u)) (g : ∀ᶠ t in 𝓝 u, Model (q t) a b c x y) :
    ∃ i j k z w, Design m z w i j k ∧ Model (q u) i j k z w ∧ Model (v u) i j k z w := by
  obtain ⟨C,rfl⟩ := Clock.exists_at u
  obtain ⟨X,Y,A,B,d,S⟩ := p.field ht
  have hq := (p.first _ ht).continuousAt
  have hv := (p.second _ ht).continuousAt
  have l := A.leaves B d hq hv h
  have chart := (read_model A g).chart l.wide (D:=C.tick)
    (fun _ => C.constants _) (fun _ => C.constants _)
  obtain ⟨i,j,k,z,w,F,Z⟩ := stencil ⟨S,l,N⟩ chart
  obtain ⟨z',w',f,rfl,rfl⟩ := Design.rational (m:=m) C.embed F
  have V := Z.velocity d (fun _ => C.constants _) (fun _ => C.constants _)
  exact ⟨i,j,k,z',w',f,eval_model A hq Z,eval_model B hv V⟩

theorem snapshot (p : Four.Physical m I q v) (N : 3 < Fintype.card ι) (hu : u ∈ I)
    (np : ¬Plane I q) (g : ∀ᶠ t in 𝓝 u, Model (q t) a b c x y) :
    ∃ t ∈ I, ∃ i j k z w, Design m z w i j k ∧
       Model (q t) i j k z w ∧ Model (v t) i j k z w := by
  have near := (p.open_time.eventually_mem hu).and g.eventually_nhds
  have wd : ∃ t, Wide (q t) ∧ t∈I ∧ ∀ᶠ s in 𝓝 t,Model (q s) a b c x y := by
    by_contra e
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i,j,ij⟩ := exists_pair_ne ι
    exact np (p.line hu ij (near.mono fun t b k => e ⟨t,k,b⟩))
  obtain ⟨t,w,ht,r⟩ := wd
  exact ⟨t,ht,instant p N ht (p.tipped ht w r.self_of_nhds.flat np) r⟩

end Chords
