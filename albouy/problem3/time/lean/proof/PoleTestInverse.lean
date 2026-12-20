import PoleJacobiReadback
import PatchLevel

/-! Eight independent linear observations recover a chart section. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
variable (p : Site)


abbrev Box := Fin 8 → ℝ

def code (z : State) : Box :=
  ![z.1 0,z.1 1,z.1 2,z.2.1 0,z.2.1 1,z.2.1 2,p.n z 0,p.n z 1]

def plain (b : Box) : State :=
  (![b 0,b 1,b 2],![b 3,b 4,b 5],0)

def lead (b : Box) := p.C (plain b) 2
def decode (b : Box) : State :=
  ((plain b).1,(plain b).2.1,![b 7/p.lead b,-(b 6/p.lead b),0])

lemma lead_of (z : State) : p.lead (p.code z) = p.C z 2 := by
  simp [lead,code,plain,C,biv,cross]

lemma lead_decode (b : Box) : p.C (p.decode b) 2 = p.lead b := rfl

lemma right (b : Box) (a : p.lead b ≠ 0) : p.code (p.decode b) = b := by
  have s : p.n (p.decode b) 0 = b 6 := by
    change p.C (p.decode b) 1 * 0 - p.C (p.decode b) 2 * (-(b 6/p.lead b)) = _
    rw [lead_decode,mul_zero,mul_neg,zero_sub,neg_neg,mul_div_cancel₀ _ a]
  have t : p.n (p.decode b) 1 = b 7 := by
    change p.C (p.decode b) 2 * (b 7/p.lead b) - p.C (p.decode b) 0 * 0 = _
    rw [lead_decode,mul_zero,sub_zero,mul_div_cancel₀ _ a]
  unfold code
  rw [s,t]
  ext i
  fin_cases i <;> rfl

lemma left {z : State} (k : p.C z 2 ≠ 0) (j : z.2.2 2 = 0) : p.decode (p.code z) = z := by
  apply Prod.ext
  · ext i; fin_cases i <;> rfl
  apply Prod.ext
  · ext i; fin_cases i <;> rfl
  ext i
  fin_cases i
  · change p.n z 1 / p.lead (p.code z) = z.2.2 0
    rw [lead_of]
    change (p.C z 2*z.2.2 0 - p.C z 0*z.2.2 2)/p.C z 2 = _
    rw [j,mul_zero,sub_zero,mul_div_cancel_left₀ _ k]
  · change -(p.n z 0 / p.lead (p.code z)) = z.2.2 1
    rw [lead_of]
    change -((p.C z 1*z.2.2 2 - p.C z 2*z.2.2 1)/p.C z 2) = _
    rw [j,mul_zero,zero_sub,neg_div,mul_div_cancel_left₀ _ k,neg_neg]
  · exact j.symm

end
end Three.PoleChart.Site
