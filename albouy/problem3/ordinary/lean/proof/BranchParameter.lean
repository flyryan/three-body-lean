import BranchReflect

/-! A reduced nonunit persists under a quadratic extension by a unit. -/
namespace Three.Branch
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {E : Type*} [Field E] {S T B : Subring E} {u v t x y z : E}
    {J : Type*} {r : J → E} {I : Finset J} {i j : J}


structure Parameter (S : Subring E) (u : E) : Prop where
  mem : u∈S
  ne : u≠0
  missing : u⁻¹∉S
  half : (2:E)⁻¹∈S
  red : Reduced S u
  fin : IsNoetherianRing S

lemma Parameter.renew (a : Parameter S u) (h : x∈S) (k : x≠0)
    (g : Multiple S x u) (e : Multiple S u x) : Parameter S x := by
  refine ⟨h,k,?_,a.half,?_,a.fin⟩
  · intro m
    obtain ⟨b,l,w⟩ := e
    have z : u*(b*x⁻¹)=1 := by rw [←mul_assoc,←w,mul_inv_cancel₀ k]
    exact a.missing ((inv_eq_of_mul_eq_one_right z).symm ▸ S.mul_mem l m)
  · intro y r n p
    obtain ⟨b,l,w⟩ := p
    obtain ⟨c,i,t⟩ := a.red r n (w.symm ▸ e.times l)
    exact t.symm ▸ g.times i

lemma Parameter.unit_ext [CharZero E] (a : Parameter S u) (p : t*t∈S)
    (n : t≠0) (g : Separate S t) (h : (t*t)⁻¹∈S) : Parameter (root S t p) u := by
  let _ := a.fin
  refine ⟨old_mem p a.mem,a.ne,?_,old_mem p a.half,
    unramified p a.red a.mem g a.half n h,root_noetherian p⟩
  intro k
  obtain ⟨x,i,e⟩ := contract_root p g a.mem a.ne S.one_mem
    ⟨_,k,(mul_inv_cancel₀ a.ne).symm⟩
  exact a.missing ((inv_eq_of_mul_eq_one_right e.symm).symm ▸ i)

lemma Parameter.branch (a : Parameter S (t*t)) (g : Separate S t) :
    Parameter (root S t a.mem) t := by
  let _ := a.fin
  refine ⟨adjoined _,left_ne_zero_of_mul a.ne,?_,old_mem _ a.half,
    ramify a.mem a.red g,root_noetherian _⟩
  intro m
  obtain ⟨x,i,e⟩ := divide_branch a.mem g S.one_mem
    ⟨_,m,(mul_inv_cancel₀ (left_ne_zero_of_mul a.ne)).symm⟩
  exact a.missing ((inv_eq_of_mul_eq_one_right e.symm).symm ▸ i)

end
end Three.Branch
