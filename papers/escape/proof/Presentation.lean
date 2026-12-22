import Specialize

/-! The actual coordinate ring on the collision-free cover has exactly
the three specified relations on its distance units. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial SquareClasses Graph

lemma position_mem (p) : positions p∈domain := by
  rw [←pos_eval]
  exact chart.atQ_mem domain_positions p
def pos : Poly ℝ →+* domain := positions.codRestrict domain position_mem
def line (r : ℝ) : domain := pos (C r)
def Q (i : Idx) : domain := pos (X i)
def ρ (e : Edge) : domain := ⟨distance e,domain_dist e⟩
def recip (e : Edge) : domain := ⟨(distance e)⁻¹,domain_inverse e⟩

lemma distance_pair (e) : distance e*distance e=positions (square e) := by
  rw [distance_sq,← map_dot];rfl
lemma distance_ne (e) : distance e≠0 := by
  have nz := length_ne e
  rw [←distance_sq] at nz
  exact left_ne_zero_of_mul nz
lemma ρ_pair (e) : ρ e*ρ e=pos (square e) := Subtype.ext (distance_pair e)
lemma ρ_recip (e) : ρ e*recip e=1 := Subtype.ext (mul_inv_cancel₀ (distance_ne e))
def lengthUnit (e : Edge) : domainˣ := ⟨ρ e,recip e,ρ_recip e,by rw [mul_comm,ρ_recip]⟩

lemma generators {B : Subring K} (a : ∀ p, positions p∈B)
    (b : ∀ e, distance e∈B) (c : ∀ e, (distance e)⁻¹∈B) : domain≤B := by
  apply domain_le
  refine ⟨⟨?_,fun i => a (X (Sum.inl i)),fun i => a (X (Sum.inr i)),b .x,b .y,b .z⟩,c⟩
  rintro _ ⟨r,rfl⟩
  exact a (C r)

lemma induction_domain {B : Subring domain} (a : ∀ p, pos p∈B)
    (b : ∀ e, ρ e∈B) (c : ∀ e, recip e∈B) (x : domain) : x∈B := by
  have inc : domain≤B.map domain.subtype :=
    generators (fun p => ⟨pos p,a p,rfl⟩) (fun e => ⟨ρ e,b e,rfl⟩) (fun e => ⟨recip e,c e,rfl⟩)
  obtain ⟨v,hv,ev⟩ := inc x.property
  exact (show v=x from Subtype.ext ev) ▸ hv

variable {T : Type*} [CommRing T]
lemma position_fixed {σ : K →+* K} (h : Fixes cover σ) (p) : σ (positions p)=positions p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact h.base _ ⟨a,rfl⟩
  | add p q a b => rw [map_add,map_add,a,b]
  | mul_X p i a =>
    rw [map_mul,map_mul,a]
    cases i with
    | inl i => rw [show σ (positions (X (Sum.inl i)))=positions (X (Sum.inl i)) from congrFun h.pos i]
    | inr i => rw [show σ (positions (X (Sum.inr i)))=positions (X (Sum.inr i)) from congrFun h.other i]

lemma graph_exists (f : Poly ℝ →+* T) (d : Edge → Tˣ)
    (sq : ∀ e, (d e:T)*(d e:T)=f (square e)) :
    ∃ S : Subring (K × T), Sound S ∧ (∀ p, (positions p,f p)∈S) ∧
      ∀ e, (distance e,(d e:T))∈S := by
  let S := (positions.prod f).range
  let r (e) := (distance e,(d e:T))
  have mem (e) : r e*r e∈S :=
    ⟨square e,Prod.ext (distance_pair e).symm (sq e).symm⟩
  have s : Sound S := by
    rintro _ ⟨p,rfl⟩ h
    have hp := (map_eq_zero_iff _ pos_inj).mp (show positions p=0 from h)
    exact (show f p=0 by rw [hp,map_zero])
  have fixed {σ} (h : Fixes cover σ) : Fixed S σ := by
    rintro _ ⟨p,rfl⟩
    exact position_fixed h p
  have h := chart.independent streaming.choose_spec.1 streaming.choose_spec.2
  obtain ⟨σ,fσ,_,sa,_,_⟩ := sign_change chart.holds h (x:= -cover.a)
    (y:=cover.b) (z:=cover.c) (by ring) rfl rfl
  obtain ⟨τ,fτ,_,ta,tb,_⟩ := sign_change chart.holds h (x:=cover.a)
    (y:= -cover.b) (z:=cover.c) rfl (by ring) rfl
  obtain ⟨υ,fυ,_,ua,ub,uc⟩ := sign_change chart.holds h (x:=cover.a)
    (y:=cover.b) (z:= -cover.c) rfl rfl (by ring)
  have a := mem .x
  have b := old_mem a (mem .y)
  have c := old_mem b (old_mem a (mem .z))
  have sa' := extend_sound s (fixed fσ) sa (distance_ne _) a
  have sb' := extend_sound sa' (extend_fixed (fixed fτ) ta a) tb (distance_ne _) b
  have sc' := extend_sound sb' (extend_fixed (extend_fixed (fixed fυ) ua a) ub b) uc (distance_ne _) c
  refine ⟨_,sc',fun p => old_mem c (old_mem b (old_mem a (show (positions p,f p)∈S from ⟨p,rfl⟩))),?_⟩
  intro e
  cases e
  · exact old_mem c (old_mem b (root_self a))
  · exact old_mem c (root_self b)
  · exact root_self c

theorem universal (f : Poly ℝ →+* T) (d : Edge → Tˣ)
    (sq : ∀ e, (d e:T)*(d e:T)=f (square e)) :
    ∃! φ : domain →+* T, (∀ p, φ (pos p)=f p) ∧ ∀ e, φ (ρ e)=(d e:T) := by
  obtain ⟨S,s,a,b⟩ := graph_exists f d sq
  have inc : domain≤Graph.fst (fractions S) :=
    generators (fun p => ⟨_,included (a p)⟩) (fun e => ⟨_,included (b e)⟩)
      (fun e => ⟨_,inverse (b e) (distance_ne e)⟩)
  obtain ⟨φ,k⟩ := Graph.lift (sound_fractions s) inc
  have i (p) := k (pos p) _ (included (a p))
  have j (e) := k (ρ e) _ (included (b e))
  refine ⟨φ,⟨i,j⟩,?_⟩
  rintro ψ ⟨u,v⟩
  apply DFunLike.ext
  have same (e) : ψ (recip e)=φ (recip e) := by
    apply (d e).isUnit.mul_left_cancel
    rw [←v,←map_mul,ρ_recip,map_one,v,←j,←map_mul,ρ_recip,map_one]
  exact induction_domain (B:=ψ.eqLocus φ) (fun p => (u p).trans (i p).symm)
    (fun e => (v e).trans (j e).symm) same

#print axioms universal
end
end Three.RealPhase
