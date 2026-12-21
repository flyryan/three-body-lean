module

public import ExitTest.Model

@[expose] public section
noncomputable section
namespace ExitTest

open Set Filter Topology

variable {σ : Type} {D : FieldLaw σ} {s p q : Poly σ}
namespace Route
variable (r : Route D s p) (v : Model D s)
def tests : ListOfTests := ⟨fun i => v.read (r.member i),r.top⟩

lemma bound_ideal (h : q ∈ Ideal.span (r.member '' Iic r.top)) :
    (r.tests v).Small (fun t => v.eval t q / t) := by
  suffices ∀ a, (r.tests v).Small (fun t => v.eval t (a*q) / t) by
    simpa using this 1
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,b,rfl⟩:=hx
    intro a
    simp only [map_mul]
    exact ListOfTests.multiple (L:=r.tests v) (i:=i) b (v.slow a)
  | zero =>
    intro a
    simp only [mul_zero,map_zero,zero_div]
    exact ListOfTests.nil _
  | add x y _ _ hx hy =>
    intro a
    simp only [mul_add,map_add,add_div]
    exact ListOfTests.add (hx a) (hy a)
  | smul b x _ h =>
    intro a
    simpa only [smul_eq_mul,mul_assoc] using h (a*b)

lemma bounded (i : ℕ) (a : i ≤ r.top) :
    (r.tests v).Small (fun t => v.eval t (r.member (i+1)) / t) := by
  apply r.bound_ideal v
  rcases a.eq_or_lt with h|h
  · rw [h];exact r.last
  exact Ideal.subset_span ⟨i+1,mem_Iic.mpr h,rfl⟩

theorem exact_test :
    (∀ᶠ t in atTop,v.eval t p=0) ↔ ∀ i ≤ r.top, v.trace (r.member i)=0 := by
  constructor
  · intro a i _
    have almost (j : ℕ) : ∀ᶠ t in atTop,v.eval t (r.member j)=0 := by
      induction j with
      | zero => rwa [r.first]
      | succ j h => exact v.forward (r.link j) h
    exact (v.vanish _).mp (tendsto_const_nhds.congr' ((almost i).mono fun _ e => e.symm))
  · intro a
    have y : ∀ᶠ t in atTop, ∀ i ≤ r.top, v.eval t (r.member i)=0 :=
      ListOfTests.zero (L:=r.tests v)
        (fun i b => v.backward _ (r.link i) (a i b) (r.bounded v i b))
        (fun i b => (v.vanish _).mpr (a i b))
    exact y.mono fun t g => by simpa only [r.first] using g 0 (Nat.zero_le _)

end Route

end ExitTest
