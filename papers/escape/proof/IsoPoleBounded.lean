import IsoPencilFinal

/-! Elements confined to a finite differential module form a differential ring. -/
namespace Three.IsoPole
noncomputable section
open ZPlane Polynomial
variable {E : Type*} [Field E] {D : E → E} {x y z w v c : E} {A : Subring E}


def stable (D : E → E) (M : Submodule A E) : Prop := ∀ x∈M,D x∈M

def bounded (A : Subring E) (D : E → E) (x : E) :=
  ∃ M : Submodule A E,M.FG ∧ stable D M ∧ x∈M

lemma stable.add (d : Law D) {M N : Submodule A E}
    (h : stable D M) (g : stable D N) : stable D (M ⊔ N) := by
  intro b i
  obtain ⟨x,a,y,b,rfl⟩:=Submodule.mem_sup.mp i
  rw [d.add]
  exact Submodule.mem_sup.mpr ⟨_,h _ a,_,g _ b,rfl⟩

lemma stable.mul (d : Law D) {M N : Submodule A E}
    (h : stable D M) (g : stable D N) : stable D (M*N) := by
  intro b i
  refine Submodule.mul_induction_on (C:=fun x=>D x∈M*N) i ?_ ?_
  · intro u a v b
    rw [prodD d]
    exact (M*N).add_mem (Submodule.mul_mem_mul (h _ a) b) (Submodule.mul_mem_mul a (g _ b))
  intro x y i j
  rw [d.add]
  exact (M*N).add_mem i j

lemma bounded.add (d : Law D) (a : bounded A D x) (b : bounded A D y) :
    bounded A D (x+y) := by
  obtain ⟨M,f,g,i⟩:=a
  obtain ⟨N,u,v,j⟩:=b
  exact ⟨M⊔N,f.sup u,g.add d v,Submodule.mem_sup.mpr ⟨_,i,_,j,rfl⟩⟩

lemma bounded.mul (d : Law D) (a : bounded A D x) (b : bounded A D y) :
    bounded A D (x*y) := by
  obtain ⟨M,f,g,i⟩:=a
  obtain ⟨N,u,v,j⟩:=b
  exact ⟨M*N,f.mul u,g.mul d v,Submodule.mul_mem_mul i j⟩

lemma bounded.diff (a : bounded A D x) : bounded A D (D x) := by
  obtain ⟨M,f,g,i⟩:=a
  exact ⟨M,f,g,g _ i⟩

lemma bounded.neg (a : bounded A D x) : bounded A D (-x) := by
  obtain ⟨M,f,g,i⟩:=a
  exact ⟨M,f,g,M.neg_mem i⟩

end
end Three.IsoPole
