module

public import LinePencil.Conversion
public import LineMoment.Tests

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical

open Beam Strait
variable {m X Y Z : Label→ℝ} {u v p q d t : ℝ}

def tests (m X Y : Label→ℝ) := ∀ t α β : ℝ,
  ∃ a b : ℝ,Comb X Y (response m X Y (sample t α β 1 0)) a b

lemma three {L : Grid Label} (h : Plot X Y L) (k : Lower m X Y L 3) : tests m X Y := by
  intro t α β
  let Z₀ := (Polynomial.X : Polynomial ℝ)-Polynomial.C t
  let f := (Z₀-Polynomial.C α)*(Z₀-Polynomial.C β)
  have e (r : ℝ) : f.eval r=sample t α β 1 0 r := by
    simp [sample,tilt,f,Z₀]
  have a : Z₀.natDegree≤1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have l (u : ℝ) : (Z₀-Polynomial.C u).natDegree≤1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le a (by simp))
  have c : f.natDegree≤2 := Polynomial.natDegree_mul_le.trans (Nat.add_le_add (l α) (l β))
  have z:=all_lower (k:=2) k f c
  simp only [e] at z
  exact h.xGood.join h.yGood z h.free

lemma tests.permute (h : tests m X Y) (σ : Equiv.Perm Label) :
    tests (m ∘ σ) (X ∘ σ) (Y ∘ σ) := by
  intro t α β
  obtain ⟨a,b,l⟩:=h t α β
  have z (i) : response (m ∘ σ) (X ∘ σ) (Y ∘ σ) (sample t α β 1 0) i =
      response m X Y (sample t α β 1 0) (σ i) :=
    Equiv.sum_comp σ (fun j => pull m X (σ i) j*sample t α β 1 0 (rel X Y (σ i) j))
  refine ⟨a,b,fun i j=>?_⟩
  rw [z,z]
  exact l _ _

set_option maxHeartbeats 1000000 in
lemma extract (h : Chart X Y u v p q d t) (g : tests m X Y) :
    balance m (weights u v p q) u v p q := by
  intro α β
  obtain ⟨k,l,comb⟩:=g t α β
  have z:=h.annihilate comb
  have hd:=h.hd
  have hu:=h.hu
  have hv:=h.hv
  have a := directed (i:=0) (j:=1) (r:=0) (l:=1) (t:=t) hd
    (by positivity) (show X 1-X 0=d*1 by linear_combination h.x1)
    (show Y 1-Y 0=d*1*(t+0) by
      linear_combination h.y1) m (weights u v p q) α β 1 0
  have b := directed (i:=1) (j:=2) (r:=(p/u)) (l:=u) (t:=t) hd
    (by positivity) (show X 2-X 1=d*u by linear_combination h.x2-h.x1)
    (show Y 2-Y 1=d*u*(t+(p/u)) by
      rw [mul_add,show d*u*(p/u)=d*p by field_simp]
      linear_combination h.y2-h.y1) m (weights u v p q) α β 1 0
  have c := directed (i:=2) (j:=3) (r:=((q-p)/v)) (l:=v) (t:=t) hd
    (by positivity) (show X 3-X 2=d*v by linear_combination h.x3-h.x2)
    (show Y 3-Y 2=d*v*(t+((q-p)/v)) by
      rw [mul_add,show d*v*((q-p)/v)=d*(q-p) by field_simp]
      linear_combination h.y3-h.y2) m (weights u v p q) α β 1 0
  have d' := directed (i:=0) (j:=2) (r:=(p/(1+u))) (l:=(1+u)) (t:=t) hd
    (by positivity) (show X 2-X 0=d*(1+u) by linear_combination h.x2)
    (show Y 2-Y 0=d*(1+u)*(t+(p/(1+u))) by
      rw [mul_add,show d*(1+u)*(p/(1+u))=d*p by field_simp]
      linear_combination h.y2) m (weights u v p q) α β 1 0
  have e := directed (i:=1) (j:=3) (r:=(q/(u+v))) (l:=(u+v)) (t:=t) hd
    (by positivity) (show X 3-X 1=d*(u+v) by linear_combination h.x3-h.x1)
    (show Y 3-Y 1=d*(u+v)*(t+(q/(u+v))) by
      rw [mul_add,show d*(u+v)*(q/(u+v))=d*q by field_simp]
      linear_combination h.y3-h.y1) m (weights u v p q) α β 1 0
  have f := directed (i:=0) (j:=3) (r:=(q/(1+u+v))) (l:=(1+u+v)) (t:=t) hd
    (by positivity) (show X 3-X 0=d*(1+u+v) by linear_combination h.x3)
    (show Y 3-Y 0=d*(1+u+v)*(t+(q/(1+u+v))) by
      rw [mul_add,show d*(1+u+v)*(q/(1+u+v))=d*q by field_simp]
      linear_combination h.y3) m (weights u v p q) α β 1 0
  simp only [apply₄,scatter,self] at z
  linear_combination d^2*z - a - b - c - d' - e - f

end LinePencil
