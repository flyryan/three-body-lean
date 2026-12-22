import Equations

/-! The derivation on the actual real algebra, including the equations
on all generators and the intrinsic criterion for tangency. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable (m : Data)

def closed : Subring Phase where
  carrier := {p | ∃ r : Phase, ι r=m.system.flow (ι p)}
  zero_mem' := ⟨0,by rw [map_zero,m.system.flow_law.zero]⟩
  one_mem' := ⟨0,by rw [map_one,map_zero,m.system.flow_law.one]⟩
  add_mem' := by
    rintro a b ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨r+s,by rw [map_add,map_add,m.system.flow_law.add,hr,hs]⟩
  neg_mem' := by
    rintro a ⟨r,h⟩
    exact ⟨-r,by rw [map_neg,map_neg,m.system.flow_law.neg,h]⟩
  mul_mem' := by
    rintro a b ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨r*b+a*s,by rw [map_add,map_mul,map_mul,map_mul,prodD m.system.flow_law,hr,hs]⟩

lemma all_closed (p : Phase) : p∈m.closed := by
  have base (p) : C (pos p)∈m.closed := by
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨0,(map_zero ι).trans (m.flow_line a).symm⟩
    | add p q hp hq => rw [map_add,map_add];exact m.closed.add_mem hp hq
    | mul_X p i hp => rw [map_mul,map_mul];exact m.closed.mul_mem hp ⟨_,(m.flow_pos i).symm⟩
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact induction_domain (B:=m.closed.comap C) base
      (fun e => ⟨_,(m.flow_length e).symm⟩) (fun e => ⟨_,(m.flow_inv e).symm⟩) a
  | add p q hp hq => exact m.closed.add_mem hp hq
  | mul_X p i hp => exact m.closed.mul_mem hp ⟨_,(m.flow_vel i).symm⟩

def derivative (p : Phase) : Phase := Classical.choose (m.all_closed p)
lemma derivative_emb (p) : ι (m.derivative p)=m.system.flow (ι p) := Classical.choose_spec (m.all_closed p)
lemma law : Law m.derivative where
  add a b := by
    apply embed_inj domain
    rw [m.derivative_emb,map_add,m.system.flow_law.add,map_add,m.derivative_emb,m.derivative_emb]
  mul a b := by
    change m.derivative (a*b)=m.derivative a*b+a*m.derivative b
    apply embed_inj domain
    rw [m.derivative_emb,map_mul,prodD m.system.flow_law,map_add,map_mul,map_mul,
      m.derivative_emb,m.derivative_emb]

lemma Dconst (r) : m.derivative (C (line r))=0 :=
  embed_inj domain (by rw [m.derivative_emb,m.flow_line,map_zero])
lemma Dq (i) : m.derivative (C (Q i))=X i :=
  embed_inj domain (by rw [m.derivative_emb,m.flow_pos])
lemma Dv (i) : m.derivative (X i)=C (m.forceCoord i) :=
  embed_inj domain (by rw [m.derivative_emb,m.flow_vel])
lemma Dρ (e) : m.derivative (C (ρ e))=radial e :=
  embed_inj domain (by rw [m.derivative_emb,m.flow_length])
lemma Dinv (e) : m.derivative (C (recip e))= -(C (recip e)^2*radial e) :=
  embed_inj domain (by rw [m.derivative_emb,m.flow_inv])

def Invariant (I : Ideal Phase) := ∀ p∈I, m.derivative p∈I

lemma tangent (I : Ideal Phase) : m.Invariant I ↔ Tangent I m.system.flow := by
  constructor
  · intro h p hp
    exact ⟨_,h p hp,m.derivative_emb p⟩
  · intro h p hp
    obtain ⟨a,ha,eq⟩ := h p hp
    rw [show m.derivative p=a from embed_inj domain ((m.derivative_emb p).trans eq.symm)]
    exact ha

lemma classic_pre (F) : ∃ p : Phase, ι p=m.system.classical F :=
  m.system.forms_in_phase domain_positions (fun e => m.rho e ▸ domain_inverse e)
    (show m.system.classical F∈m.system.classical.range from ⟨F,rfl⟩)

def relation : InvariantPolynomial ℝ →+* Phase where
  toFun F := (m.classic_pre F).choose
  map_one' := embed_inj domain (((m.classic_pre 1).choose_spec.trans (map_one _)).trans (map_one _).symm)
  map_zero' := embed_inj domain (((m.classic_pre 0).choose_spec.trans (map_zero _)).trans (map_zero _).symm)
  map_add' F G := by
    apply embed_inj domain
    rw [(m.classic_pre _).choose_spec,map_add,map_add,(m.classic_pre _).choose_spec,
      (m.classic_pre _).choose_spec]
  map_mul' F G := by
    apply embed_inj domain
    rw [(m.classic_pre _).choose_spec,map_mul,map_mul,(m.classic_pre _).choose_spec,
      (m.classic_pre _).choose_spec]

lemma relation_emb (F) : ι (m.relation F)=m.system.classical F := (m.classic_pre F).choose_spec
lemma constant_relation (F) : m.derivative (m.relation F)=0 := by
  apply embed_inj domain
  rw [m.derivative_emb,m.relation_emb,map_zero]
  exact m.system.all_conserved (show m.system.classical F∈m.system.classical.range from ⟨F,rfl⟩)

theorem consequence {I : Ideal Phase} (d : Divisor I) (i : m.Invariant I) :
    ∃ F : InvariantPolynomial ℝ, F≠0 ∧ m.relation F≠0 ∧ m.relation F∈I ∧
      I∈(Ideal.span {m.relation F}).minimalPrimes := by
  obtain ⟨F,p,nf,np,e,h,k⟩ := classification m d ((m.tangent I).mp i)
  exact ⟨F,nf,by rw [show m.relation F=p from embed_inj domain ((m.relation_emb F).trans e.symm)]
                 exact ⟨np,h,k⟩⟩

#print axioms consequence
end
end Three.RealPhase.Data
