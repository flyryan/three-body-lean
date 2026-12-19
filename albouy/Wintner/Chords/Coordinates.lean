module

public import Chords.Contact

/-! The motion on a neighborhood is affine if one fixed planar point set maps to the configurations there. No smooth choice of affine maps is required. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


def Placed (x y : ι → ℝ) (X : Row ι ℝ) : Prop :=
  ∃ A B : V ℝ,∀ i j, X i-X j=(x i-x j) • A+(y i-y j) • B

def LocalAffine (I : Set ℝ) (q : ℝ → Row ι ℝ) : Prop :=
  ∃ u∈I, ∃ x y, ∀ᶠ t in 𝓝 u, Placed x y (q t)

theorem Model.placed {X : Row ι ℝ} (h : Model X a b c x y) : Placed x y X :=
  ⟨X a-X b,X c-X b,h.edges⟩

theorem Placed.choose {X : Row ι ℝ} (p : Placed x y X) (h : Wide X) :
    ∃ a b c u v, ∀ Y : Row ι ℝ,Placed x y Y → Model Y a b c u v := by
  obtain ⟨A,B,r⟩ := p
  obtain ⟨j,i,k,t⟩ := h
  let u (l) := x l-x j
  let v (l) := y l-y j
  let det (l r) := u l*v r-v l*u r
  have ne : det i k≠0 := by
    intro e
    apply t
    rw [r i j,r k j,chart_cross,show (x i-x j)*(y k-y j)-(y i-y j)*(x k-x j)=0 from e,zero_smul]
  refine ⟨i,j,k,fun l => det l k/det i k,fun l => det i l/det i k,?_⟩
  rintro Y ⟨U,W,g⟩ l
  rw [g l j,g i j,g k j]
  ext z
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  unfold det u v
  ring

theorem LocalAffine.reduce [Fintype ι] (g : LocalAffine I q) (p : Four.Physical m I q v)
    (N : 3 < Fintype.card ι) (np : ¬Plane I q) :
    ∃ t∈I,∃ i j k x y,Design m x y i j k ∧ Model (q t) i j k x y ∧ Model (v t) i j k x y := by
  obtain ⟨u,hu,x,y,h⟩ := g
  have wide : ∃ X,Placed x y X ∧ Wide X := by
    by_contra e
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i,j,ij⟩ := exists_pair_ne ι
    exact np (p.line hu ij (h.mono fun _ t k => e ⟨_,t,k⟩))
  obtain ⟨X,d,w⟩ := wide
  obtain ⟨i,j,k,z,t,f⟩ := d.choose w
  exact snapshot p N hu np (a:=i) (b:=j) (c:=k) (x:=z) (y:=t) (h.mono fun _ s => f _ s)

end Chords
