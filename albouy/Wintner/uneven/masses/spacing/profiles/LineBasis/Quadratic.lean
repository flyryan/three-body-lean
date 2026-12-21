module

public import LineBasis.Secants

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam
open LineGuard EqualStep


variable {m : Label→ℝ} {u v l a β δ t p g : ℝ}

lemma unit_spoke (s : 2<u) (r : u<v) (k : 0<m 3) (h : Balanced m u v l)
    (f : Family m u v l a β δ t p g) (e : 4*β^2=1) : δ≠0 := by
  rintro rfl
  have nt:=f.depth.resolve_left (not_not.mpr rfl)
  have d : β≠0:=by intro q;rw [q] at e;norm_num at e
  have c:=((f.adjust (inv_ne_zero nt)).low h).1
  rw [mul_zero,inv_mul_cancel₀ nt] at c
  exact mul_ne_zero d (tip_negative k s r).ne c

def admits (m : Label→ℝ) (u v t : ℝ) :=
  bend (sites u v) (shape 1 t) (gravity m (sites u v))=0

private def evaluate (X : Label→ℝ) (M : (Label→ℝ) →ₗ[ℝ] (Label→ℝ)) (r : ℝ) :=
  bend X (shape 1 r) M

set_option maxHeartbeats 1200000 in
private lemma differences (X : Label→ℝ) (M : (Label→ℝ) →ₗ[ℝ] (Label→ℝ)) (x y z : ℝ) :
    (y-z)*evaluate X M x+(z-x)*evaluate X M y+(x-y)*evaluate X M z =
      (x-y)*(x-z)*(y-z)*bend X (shape 0 1) M := by
  have c (j : ℝ) : shape 1 j=shape 1 0+j • shape 0 1:=by
    funext i
    rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;> simp [shape]
  unfold evaluate
  rw [c x,c y,c z]
  simp only [LineGuard.bend,bracket_eq,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem two_directions (s : 2<u) (r : u<v) (k : 0<m 3) :
    ∃ S : Finset ℝ,S.card≤2 ∧ ∀ t,admits m u v t → t∈S := by
  by_cases h : ∃ x y,x≠y ∧ admits m u v x ∧ admits m u v y
  · obtain ⟨x,y,n,f,c⟩:=h
    refine ⟨{x,y},by simp [n],fun z q=>?_⟩
    by_contra d
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at d
    have t:=differences (sites u v) (gravity m (sites u v)) x y z
    unfold evaluate at t
    unfold admits at f c q
    rw [f,c,q,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at t
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr n)
      (sub_ne_zero.mpr (Ne.symm d.1))) (sub_ne_zero.mpr (Ne.symm d.2)))
      (tip_negative k s r).ne t.symm
  by_cases o : ∃ x,admits m u v x
  · obtain ⟨x,e⟩:=o
    refine ⟨{x},by simp,fun z k=>Finset.mem_singleton.mpr (by
      by_contra d
      exact h ⟨z,x,d,k,e⟩)⟩
  exact ⟨∅,by simp,fun x k=>False.elim (o ⟨x,k⟩)⟩

end LineBasis
