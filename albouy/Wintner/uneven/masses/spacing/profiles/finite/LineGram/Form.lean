module

public import LinePorts.Reduction

@[expose] public section
namespace LineGram
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts Finset
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


def total (m : Col) := ∑ i,m i
def centre (m U : Col) := ∑ i,m i * U i
def work (m U V : Col) := ∑ i,m i*U i*V i

/-- Total mass times the inner product on centered columns. -/
def G (m U V : Col) := total m * work m U V - centre m U * centre m V

lemma symmetry (m U V : Col) : work m U V=work m V U := by
  refine sum_congr rfl fun i _=>?_
  ring1

lemma sym (m U V : Col) : G m U V=G m V U := by
  rw [G,G,symmetry,mul_comm (centre m U)]

lemma plus (m U V W : Col) : G m (U+V) W=G m U W+G m V W := by
  simp only [G,centre,work,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  ring1

lemma scale (m U V : Col) (c : ℝ) : G m (c • U) V = c*G m U V := by
  have a : c*centre m U=centre m (c • U) := by
    rw [centre,centre,mul_sum]
    refine sum_congr rfl fun i _=>?_
    simp only [Pi.smul_apply,smul_eq_mul];ring1
  have b : c*work m U V=work m (c • U) V := by
    rw [work,work,mul_sum]
    refine sum_congr rfl fun i _=>?_
    simp only [Pi.smul_apply,smul_eq_mul];ring1
  rw [G,G,←b,←a];ring1

lemma plusR (m U V W : Col) : G m U (V+W)=G m U V+G m U W := by
  rw [sym,plus,sym m V,sym m W]

lemma scaleR (m U V : Col) (c : ℝ) : G m U (c • V) = c*G m U V := by
  rw [sym,scale,sym]

lemma minus (m U V W : Col) : G m (U-V) W=G m U W-G m V W := by
  rw [sub_eq_add_neg,←neg_one_smul ℝ V,plus,scale]
  ring1

lemma minusR (m U V W : Col) : G m U (V-W)=G m U V-G m U W := by
  rw [sym,minus,sym m V,sym m W]

@[simp] lemma zeroR (m U : Col) : G m U 0=0 := by simp [G,work,centre]
@[simp] lemma negR (m U V : Col) : G m U (-V)= -G m U V := by
  rw [←neg_one_smul ℝ V,scaleR,neg_one_mul]

end

end LineGram
