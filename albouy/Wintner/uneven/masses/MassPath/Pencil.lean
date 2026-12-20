module

public import MassPath.Line

@[expose] public section
noncomputable section
namespace MassPath
open LineOpen Four LineGuard Set Filter Topology
open scoped Matrix Classical

variable {m b : Vec ℝ} {P : Equation} {t : ℝ}

/-- Add multiples of one fixed mass list to any starting list. -/
def change (m b : Vec ℝ) (t : ℝ) : Vec ℝ := fun i=>m i+t*b i

def parameter (m b : Vec ℝ) (t : ℝ) := m 0/(m 0+t*b 0)

def back (m b : Vec ℝ) (r : ℝ) := (m 0-r*m 0)/(r*b 0)

lemma backward (h : m 0≠0) (k : b 0≠0) (s : change m b t 0≠0) :
    back m b (parameter m b t)=t := by
  unfold change at s
  unfold back parameter
  field_simp [s,h,k]
  ring

lemma affine (h : m 0≠0) (k : b 0≠0) (s : change m b t 0≠0) :
    segment (ratios b) (ratios m) (parameter m b t)=ratios (change m b t) := by
  funext i
  unfold change at s
  change b i.succ / b 0 + (m i.succ/m 0-b i.succ/b 0)*(m 0/(m 0+t*b 0))=
    (m i.succ+t*b i.succ)/(m 0+t*b 0)
  rw [eq_div_iff s,add_mul,mul_assoc (_-_),div_mul_cancel₀ _ s]
  field_simp [h,k]
  ring

def exceptions (P : Equation) (m b : Vec ℝ) :=
  (restrict P (ratios b) (ratios m)).roots.toFinset.image (back m b)

lemma count (P : Equation) (m b : Vec ℝ) :
    (exceptions P m b).card ≤ degree P :=
  Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (control P _ _)))

theorem test (h : m 0≠0) (k : b∈region P) (s : change m b t 0≠0)
    (a : t∉exceptions P m b) : change m b t∈region P := by
  refine ⟨s,fun u=>a ?_⟩
  refine Finset.mem_image.mpr ⟨parameter m b t,?_,backward h k.1 s⟩
  rw [Multiset.mem_toFinset]
  let f:=restrict P (ratios b) (ratios m)
  have n : f≠0 := by
    intro e
    apply k.2
    rw [←at_origin P (ratios b) (ratios m)]
    change f.eval 0=0
    rw [e,Polynomial.eval_zero]
  rw [Polynomial.mem_roots n,Polynomial.IsRoot.def]
  unfold f
  rw [line_substitution,affine h k.1 s,u]

end MassPath
