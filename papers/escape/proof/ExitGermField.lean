import ExitGermTail

/-! Differentiation respects equality of germs on a sufficiently fine tail. -/
namespace Three.ExitGerm
noncomputable section
open Filter Topology Set ExitLift 
variable {f g h p q : ℝ → ℝ} {s t : ℝ}


abbrev E := Germ (point : Filter ℝ) ℝ

def put : (ℝ → ℝ) →+* E where
  toFun f := ↑f
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl

def k : ℝ →+* E := put.comp (Pi.constRingHom ℝ ℝ)
def time := put id

lemma eq : put f=put g ↔ ∀ᶠ s in F, f s=g s := Germ.coe_eq

lemma equals (u : ∀ᶠ s in atTop,f s=g s) : put f=put g := eq.mpr (u.filter_mono tail)

lemma nz (u : ∀ᶠ s in atTop,f s≠0) : put f≠0 := by
  intro r
  have e : ∀ᶠ s in F,f s=0:=eq.mp (show put f=put 0 from r)
  obtain ⟨s,h,v⟩:=(e.and (u.filter_mono tail)).exists
  exact v h

def along (f g : ℝ → ℝ) := ∀ᶠ s in atTop, HasDerivAt f (g s) s

lemma avoids (a : along f g) : ∀ᶠ s in F, f s=0 → g s=0 := by
  obtain ⟨b,h⟩:=eventually_atTop.mp a
  apply fine
  refine ⟨b,fun V v n i=>?_⟩
  by_cases z : ∀ x ∈ V, f x=0
  · refine ⟨V,v,n,Subset.rfl,?_⟩
    intro x m _
    have d : HasDerivAt f 0 x :=
      (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
        ((eventually_mem_set.mpr (v.mem_nhds m)).mono z)
    exact (h x (le_of_lt (i m))).unique d
  push Not at z
  obtain ⟨x,m,r⟩:=z
  have d := (h x (le_of_lt (i m))).continuousAt.eventually_ne r
  obtain ⟨W,j,o,u⟩:=mem_nhds_iff.mp (inter_mem (v.mem_nhds m) d)
  exact ⟨W,o,⟨x,u⟩,fun y l=>(j l).1,fun y l k=>False.elim ((j l).2 k)⟩

end
end Three.ExitGerm
