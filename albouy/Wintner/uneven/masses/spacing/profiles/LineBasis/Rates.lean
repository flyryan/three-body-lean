module

public import LineBasis.Height

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam


open LineGuard Finset
variable {m X : Label → ℝ}

def work (m X y : Label→ℝ) (i j : Label) :=
  m i*y i*(m j*baseEdges X i j*(y j-y i))
lemma dissipation (p : ∀ i,0<m i) (s : StrictMono X) (y : Label→ℝ)
    (h : ∃ i j, y i≠y j) :
    ∑ i, m i*y i*accel m (baseEdges X) y i < 0 := by
  let f := work m X y
  let z (i j : Label) := m i*m j*baseEdges X i j*(y j-y i)^2
  have a (i j : Label) : 0≤z i j:=by
    have p₀:=p i
    have p₁:=p j
    unfold z baseEdges
    positivity
  obtain ⟨i,j,n⟩:=h
  have x := s.injective.ne (show j≠i from fun k=>n (congrArg y k.symm))
  have r : 0<z i j:=by
    have p₀:=p i
    have p₁:=p j
    have hx:=sub_ne_zero.mpr x
    have hy:=sub_ne_zero.mpr (Ne.symm n)
    unfold z baseEdges
    positivity
  have pos : 0<∑ i, ∑ j,z i j := sum_pos'
    (fun i _=>sum_nonneg fun j _=>a i j)
    ⟨i,mem_univ i,sum_pos' (fun j _=>a i j) ⟨j,mem_univ j,r⟩⟩
  have e (u v : Label) : z u v = -(f u v + f v u) := by
    unfold z f work baseEdges
    rw [abs_sub_comm (X u) (X v)]
    ring
  have d : ∑ i,m i*y i*accel m (baseEdges X) y i = ∑ i, ∑ j,f i j := by
    simp only [f,work,accel,Finset.mul_sum]
  simp only [e,sum_neg_distrib,sum_add_distrib] at pos
  rw [sum_comm (f:=fun i j=>f j i)] at pos
  rw [d]
  linarith


end LineBasis
