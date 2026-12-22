import ApsisImageFunctions

/-! Clear vector-coordinate denominators and reject spurious zeros at exceptional charts. -/
namespace Three.ApsisImage
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView MvPolynomial
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {D F G : V ℝ→ℝ} {R₁ R₂ : V ℝ→V ℝ} {E : Set (V ℝ)}


def quotient (D F : V ℝ→ℝ) :=
  ∃ P Q,form P ∧ form Q ∧ ∀ x,D x≠0 → Q x≠0 ∧ F x=P x / Q x

lemma form.div (f : form F) (g : form D) : quotient D (fun x=>F x/D x) :=
  ⟨F,D,f,g,fun _ h=>⟨h,rfl⟩⟩

lemma form.lift (f : form F) : quotient D F :=
  ⟨F,_,f,form.const 1,fun _ _=>⟨one_ne_zero,(div_one _).symm⟩⟩

lemma quotient.add (f : quotient D F) (g : quotient D G) :
    quotient D (fun x=>F x+G x) := by
  obtain ⟨p,q,a,b,c⟩:=f
  obtain ⟨r,s,d,e,j⟩:=g
  refine ⟨_,_,(a.mul e).add (d.mul b),b.mul e,fun x h=>?_⟩
  obtain ⟨u,i⟩:=c x h
  obtain ⟨v,l⟩:=j x h
  refine ⟨mul_ne_zero u v,?_⟩
  change F x+G x=_
  rw [i,l]
  field_simp

lemma quotient.mul (f : quotient D F) (g : quotient D G) :
    quotient D (fun x=>F x*G x) := by
  obtain ⟨p,q,a,b,c⟩:=f
  obtain ⟨r,s,d,e,j⟩:=g
  refine ⟨_,_,a.mul d,b.mul e,fun x h=>?_⟩
  obtain ⟨u,i⟩:=c x h
  obtain ⟨v,l⟩:=j x h
  exact ⟨mul_ne_zero u v,by simp only [i,l,div_mul_div_comm]⟩

lemma quotient.sub (f : quotient D F) (g : quotient D G) :
    quotient D (fun x=>F x-G x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using f.add ((form.const (-1)).lift.mul g)

lemma quotient.test {ι:Type} {z:V ℝ→ι→ℝ} (q:∀ i,quotient D (fun x=>z x i))
    (p:MvPolynomial ι ℝ) : quotient D (fun x=>eval (z x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact (form.const c).lift
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul,eval_X]; exact a.mul (q i)

lemma quotient.transfer (q : quotient D F) (p : form D)
    (i : ∀ L,form L→(∀ z∈E,L z=0)→L A=0) (d : D A≠0)
    (b : ∀ z∈E,D z≠0→F z=0) : F A=0 := by
  obtain ⟨R,Q,h,j,l⟩:=q
  have v:=i _ (p.mul h) (by
    intro y e
    by_cases w:D y=0
    · exact mul_eq_zero_of_left w _
    obtain ⟨u,x⟩:=l y w
    exact mul_eq_zero_of_right _ ((div_eq_zero_iff.mp (x.symm.trans (b y e w))).resolve_right u))
  rw [(l A d).2,(mul_eq_zero.mp v).resolve_left d,zero_div]

end
end Three.ApsisImage
