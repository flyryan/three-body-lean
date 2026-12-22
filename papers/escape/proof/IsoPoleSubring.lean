import IsoPoleBounded

/-! A finite list of linear differential equations over a stable ring gives bounded coordinates. -/
namespace Three.IsoPole
noncomputable section
open ZPlane Polynomial
variable {E : Type*} [Field E] {D : E → E} {x y z w v c : E} {A : Subring E}


def regular (A : Subring E) (D : E → E) := ∀ x∈A,D x∈A

lemma stable_span (d : Law D) (r : regular A D) {s : Set E}
    (g : ∀ x∈s,D x∈Submodule.span A s) :
    stable D (Submodule.span A s) := by
  intro x i
  induction i using Submodule.span_induction with
  | mem y j => exact g _ j
  | zero => rw [d.zero];exact Submodule.zero_mem _
  | add x y _ _ a b => rw [d.add];exact Submodule.add_mem _ a b
  | smul a x b g =>
    change D (a.val*x)∈_
    rw [prodD d]
    exact Submodule.add_mem _ (Submodule.smul_mem _ (⟨_,r _ a.property⟩ : A) b)
      (Submodule.smul_mem _ a g)

lemma base (d : Law D) (r : regular A D) (a : x∈A) : bounded A D x := by
  refine ⟨_,Submodule.fg_span_singleton (1:E),stable_span d r ?_,?_⟩
  · rintro _ h
    obtain rfl:=Set.mem_singleton_iff.mp h
    rw [d.one]
    exact Submodule.zero_mem _
  exact Submodule.mem_span_singleton.mpr ⟨⟨x,a⟩,mul_one _⟩

def finitePart (d : Law D) (r : regular A D) : Subring E where
  carrier := {x | bounded A D x}
  zero_mem' := base d r A.zero_mem
  one_mem' := base d r A.one_mem
  add_mem' := fun a b=>bounded.add d a b
  neg_mem' := fun a=>bounded.neg a
  mul_mem' := fun a b=>bounded.mul d a b

lemma regular_finite (d : Law D) (r : regular A D) : regular (finitePart d r) D :=
  fun _ j=>bounded.diff j

end
end Three.IsoPole
