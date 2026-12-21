module

public import LinePencil.Ordered
public import LineMoment.Answer

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical

open Tilt Horizon Beam Strait Firth Set Filter Topology
variable {m : Label → ℝ} {q v : ℝ → Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {o : Label} {x y z : V ℝ} {α β γ μ : ℝ}

lemma drive_zero (m X : Label→ℝ) (i : Label) :
    drive m X i=moment m X 0 0 i := by
  simp only [Beam.drive,Strait.moment,Strait.mean]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [Strait.pull,Chords.kick,pow_zero,mul_one]
  ring

lemma contracts.permute {X : Label→ℝ} (e : contracts m X μ) (σ : Equiv.Perm Label) :
    contracts (m ∘ σ) (X ∘ σ) μ := by
  have z (i) : drive (m ∘ σ) (X ∘ σ) i=drive m X (σ i) :=
    Equiv.sum_comp σ (fun j=>m j*Chords.kick (X j-X (σ i)))
  intro i j
  rw [←drive_zero,←drive_zero,z,z,drive_zero,drive_zero]
  exact e _ _

lemma contraction (e : CenteredLine m u μ) (a : Alignment u b o x y z α β γ) :
    contracts m (axis u o x) (-μ) := by
  intro i j
  rw [along_moment m o 0 a.line a.orthogonal.en,along_moment m o 0 a.line a.orthogonal.en,
    ←sub_dotProduct,e j i,smul_dotProduct,smul_eq_mul,←axis_diff u o x]
  ring

lemma inward {X : Label→ℝ} (h : StrictMono X) (g : contracts m X μ) (p : ∀ i,0<m i) :
    0<μ := by
  have r : Pulls m X (-μ) := by
    intro i j
    rw [drive_zero,drive_zero,g i j]
    ring
  exact neg_neg_iff_pos.mp (Beam.inward p r (h (show (0:Label)<1 by decide)))

lemma direction (s : Separate m I q v u) (l : Gives m q u b)
    (f : ∀ᶠ t in atTop,leanOn (q t)) (e : CenteredLine m u μ)
    (a : Alignment u b o x y z α β γ) (np : ¬Plane I q) (g : Regular 3 β)
    (σ : Equiv.Perm Label) (r : StrictMono (axis u o x ∘ σ))
    (d : axis u o x (σ 1)-axis u o x (σ 0) ≤ axis u o x (σ 3)-axis u o x (σ 2)) :
    (axis u o x (σ 3)-axis u o x (σ 2)=axis u o x (σ 1)-axis u o x (σ 0) ∧
      axis b o y (σ 3)-axis b o y (σ 2)=axis b o y (σ 1)-axis b o y (σ 0) ∧
      m (σ 0)=m (σ 3) ∧ m (σ 1)=m (σ 2)) ∨
    ∃ U V p q₀ D t, Choice (m ∘ σ) (axis u o x ∘ σ) (axis b o y ∘ σ) U V p q₀ D t := by
  obtain ⟨i,j,w⟩:=section_area s l np a.line a.orthogonal o
  have k:=cross_area w a.along
  have h : Plot (axis u o x) (axis b o y) (frame k) :=
    ⟨axial_axis a.line s.away o,(own k).1,(own k).2,k⟩
  obtain ⟨_,_,_,_,motion⟩:=Firth.compile s l f e a h
  have z₀:=(three h (motion.build (N:=2) g).2).permute σ
  have c:=(contraction e a).permute σ
  have p : ∀ i,0<(m ∘ σ) i:=fun i=>s.run.mass (σ i)
  exact ordered r (outside h σ) d (inward r c p) c p z₀

end LinePencil
