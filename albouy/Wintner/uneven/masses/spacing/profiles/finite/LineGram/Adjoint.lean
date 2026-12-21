module

public import LineGram.Positive
public import LineBasis.Rates

@[expose] public section
namespace LineGram
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts Finset
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


variable {k : Pairs ℝ}

def Symmetric (k : Pairs ℝ) : Prop := ∀ i j, k i j=k j i

lemma cancel_pairs (f : Pairs ℝ) (h : ∀ i j,f i j= -f j i) :
    ∑ i, ∑ j,f i j=0 := by
  have a : (∑ i, ∑ j,f i j)= -(∑ i, ∑ j,f i j) := by
    conv => lhs; rw [sum_comm]
    simp only [←sum_neg_distrib]
    refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>h j i
  linarith only [a]

lemma Symmetric.drift (t : Symmetric k) (m U : Col) :
    centre m (accel m k U) = 0 := by
  simp only [centre,accel,mul_sum]
  apply cancel_pairs
  intro i j
  rw [t i j]
  ring1

lemma Symmetric.adjoint (t : Symmetric k) (m U V : Col) :
    work m U (accel m k V) = work m V (accel m k U) := by
  apply sub_eq_zero.mp
  simp only [work,accel,mul_sum,←sum_sub_distrib]
  apply cancel_pairs
  intro i j
  rw [t i j]
  ring1

lemma Symmetric.remove (t : Symmetric k) (m U V : Col) :
    G m U (act m k V)=total m * work m U (accel m k V) := by
  have a : centre m (act m k V)= -total m * accel m k V 0 := by
    simp only [centre,act_entry,mul_sub,sum_sub_distrib,←sum_mul]
    change centre m (accel m k V)-total m * _=_
    rw [t.drift,zero_sub,neg_mul]
  have b : work m U (act m k V)=work m U (accel m k V)-centre m U*accel m k V 0 := by
    simp only [work,centre,act_entry,mul_sub,sum_sub_distrib,←sum_mul]
  rw [G,b,a];ring1

lemma Symmetric.swap (t : Symmetric k) (m U V : Col) :
    G m U (act m k V)=G m V (act m k U) := by
  rw [t.remove,t.remove,t.adjoint]

lemma even_edges (X : Col) : Symmetric (baseEdges X) := by
  intro i j
  simp only [baseEdges,abs_sub_comm (X j) (X i)]

lemma even_tilt (X T : Col) : Symmetric (tilt X T) := by
  intro i j
  unfold tilt
  rw [even_edges X i j,←neg_sub (T i),←neg_sub (X i),neg_div_neg_eq]

lemma mirror (m X U V : Col) : G m U (gravity m X V)=G m V (gravity m X U) :=
  (even_edges X).swap m U V

lemma surface (m X T U V : Col) : G m U (pair m X T V)=G m V (pair m X T U) :=
  (even_tilt X T).swap m U V

lemma negative {m X U : Col} (p : ∀ i,0<m i) (s : StrictMono X) (d : Varies U) :
    G m U (gravity m X U)<0 := by
  rw [gravity,(even_edges X).remove]
  exact mul_neg_of_pos_of_neg (total_pos p) (LineBasis.dissipation p s U d)

end

end LineGram
