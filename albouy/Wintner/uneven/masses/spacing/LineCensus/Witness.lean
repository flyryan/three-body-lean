module

public import LineCensus.Pairing

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Horizon Compass Set Filter Topology
open scoped Matrix Classical

variable {m : Label→ℝ} {u : Row Label ℝ} {G : ℝ}
open EqualStep

theorem permute (π : Equiv.Perm Label) (h : Beam.Independent m u) :
    Beam.Independent (m ∘ π) (u ∘ π) := by
  intro c
  obtain ⟨r,b⟩:=c
  rw [Oar.reorder] at b
  apply h
  refine ⟨r,fun i j=>?_⟩
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using b (π.symm i) (π.symm j)

theorem move_permute (π : Equiv.Perm Label) (h : Moves m u) :
    Moves (m ∘ π) (u ∘ π) := by
  obtain ⟨σ,⟨i,r⟩,v,d⟩:=h
  refine ⟨π.trans (σ.trans π.symm),⟨π.symm i,?_⟩,fun j=>?_,fun j k=>?_⟩
  · simpa using r
  · simpa using v (π j)
  · simpa using d (π j) (π k)

def sites : Label→ℝ := ![0,1,3,4]

theorem sep : Apart (Chords.speed sites) := by
  intro i j d e
  have c : sites i=sites j:=congrFun e 2
  fin_cases i <;> fin_cases j <;> first | exact d rfl | norm_num [sites] at c

theorem axis_edge (X : Label→ℝ) (i j : Label) :
    len (Chords.speed X i-Chords.speed X j)=|X i-X j| := by
  simp [len,root_real,Chords.speed,dotProduct,Fin.sum_univ_three,←sq,
    Real.sqrt_sq_eq_abs]

theorem axis_line (X : Label→ℝ) : Beam.Straight (Chords.speed X) := by
  refine ⟨![0,0,1],?_,fun i j=>⟨X i-X j,?_⟩⟩
  · intro h
    have : (1:ℝ)=0:=congrFun h 2
    norm_num at this
  · funext k
    fin_cases k <;> simp [Chords.speed]

theorem axis_flat (X : Label→ℝ) : Flat (Chords.speed X) := by
  refine ⟨![1,0,0],?_,fun i j=>?_⟩
  · intro h
    have : (1:ℝ)=0:=congrFun h 0
    norm_num at this
  · simp [Chords.speed,dotProduct,Fin.sum_univ_three]

theorem mirrored (p : m 0=m 3 ∧ m 1=m 2) : Moves m (Chords.speed sites) := by
  have w (i : Label) : sites (flip i) + sites i=4 := by
    fin_cases i <;> norm_num [sites,EqualStep.flip,Fin.revPerm,Fin.rev]
  refine ⟨flip,⟨0,sep _ _ (by decide)⟩,pair_iff.mpr p,fun i j=>?_⟩
  rw [axis_edge,axis_edge,show sites (flip i)-sites (flip j)=-(sites i-sites j) by
    linarith [w i,w j],abs_neg]

theorem off_center (p : ∀ i,0<m i) (a : m 0=m 3) (b : m 1=m 2) :
    Beam.Independent m (Chords.speed sites) := by
  rintro ⟨r,w⟩
  have f:=congrFun (w 0 3) 2
  have g:=congrFun (w 0 1) 2
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,force,Four.Label,Fin.sum_univ_four,axis_edge] at f g
  norm_num [Chords.speed,sites] at f g
  linarith [p 0,p 1]

end LineCensus
