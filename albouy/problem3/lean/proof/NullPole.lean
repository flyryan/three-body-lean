import NullSides

/-! A derivative transverse to one polynomial prevents that
polynomial from dividing a constant of the derivative. -/
namespace Three.ZPlane
noncomputable section
variable {R E : Type*} [CommRing R]
  [Field E] {ι : R →+* E} {δ : E → E} {t w : E}

def Regular {A : Type*} [CommRing A] (i : A →+* E) (t w : E) : Prop :=
  ∃ n : ℕ, t^n*w∈i.range

lemma Regular.of_mem (h : w∈ι.range) : Regular ι t w :=
  ⟨0,by simpa using h⟩
lemma Regular.add {v} (a : Regular ι t w) (b : Regular ι t v) (ht : t∈ι.range) :
    Regular ι t (w+v) := by
  obtain ⟨n,h⟩ := a
  obtain ⟨m,k⟩ := b
  refine ⟨n+m,?_⟩
  rw [mul_add,pow_add,mul_assoc,show t^n*(t^m*w)=t^m*(t^n*w) by ring,mul_assoc]
  exact ι.range.add_mem (ι.range.mul_mem (ι.range.pow_mem ht _) h)
    (ι.range.mul_mem (ι.range.pow_mem ht _) k)
lemma Regular.mul {v} (a : Regular ι t w) (b : Regular ι t v) :
    Regular ι t (w*v) := by
  obtain ⟨n,h⟩ := a
  obtain ⟨m,k⟩ := b
  exact ⟨n+m,by rw [pow_add,mul_mul_mul_comm];exact ι.range.mul_mem h k⟩

structure Transverse {A : Type*} [CommRing A] (i : A →+* E) (δ : E → E) (x : E) : Prop where
  law : Law δ
  inj : Function.Injective i
  lift : ∃ D, Law D ∧ (∀ r, i (D r)=δ (i r)) ∧ ∃ p, Prime p ∧ i p=x ∧ ¬p∣D p

variable [IsDomain R] [WfDvdMonoid R] [Algebra ℚ R]
lemma pole {x V W : E} (tr : Transverse ι δ x) (nt : t≠0)
    (xv : x*V=W) (dt : δ t=0) (dw : δ W=0) (reg : Regular ι t V) : W=0 := by
  obtain ⟨L,d,a,p,hp,rfl,n⟩ := tr.lift
  obtain ⟨k,b,e⟩ := reg
  have ht : δ (t^k)=0 := by
    clear e
    induction k with
    | zero => rw [pow_zero,tr.law.one]
    | succ k ih => rw [pow_succ,prodD tr.law,ih,dt,zero_mul,mul_zero,add_zero]
  have h : ι (p*b)=t^k*W := by rw [map_mul,e,←xv];ring
  have f : L (p*b)=0 := by
    apply tr.inj
    rw [map_zero,a,h,prodD tr.law,ht,dw,zero_mul,mul_zero,add_zero]
  by_contra nn
  have nk : p*b≠0 := by
    intro z
    rw [z,map_zero] at h
    exact mul_ne_zero (pow_ne_zero _ nt) nn h.symm
  exact n (stable_factor d hp nk (dvd_mul_right p b) (by rw [f];exact dvd_zero _))

namespace Top
variable {j : Top E} {D : E → E} {a b : E}

def frame (j : Top E) (δ : E → E) : Prop :=
  δ j.t=0 ∧ δ j.s=0 ∧ δ j.z=0 ∧ δ j.gt=0 ∧ δ j.gs=0 ∧ δ j.gz=0

structure Visible (j : Top E) (D δ : E → E) (ι : R →+* E) (a b : E) : Prop where
  pair : j.Pair D a b
  regular : ∃ p∈(track pair.line.law).ratios,
    2*(j.x a b*j.y a b)*D p-(j.u a b*j.y a b+j.v a b*j.x a b)*p=2*j.force a b ∧
    Regular ι j.t (D p)
  safe : Transverse ι δ (j.disk a b)
  da : δ a=0
  db : δ b=0

lemma Visible.zero [CharZero E] (h : j.Visible D δ ι a b) (f : j.Flat) (k : j.frame δ)
    (ht : j.t∈ι.range) (hs : Regular ι j.t j.gs) : j.turn a b=0 := by
  obtain ⟨p,u,eq,r⟩ := h.regular
  have d := h.safe.law
  obtain ⟨dt,ds,dz,dgt,dgs,dgz⟩ := k
  have v : δ (j.turn a b)=0 := by
    simp only [turn,l,m,d.add,d.sub,prodD d,h.da,h.db,dz,dt,ds,dgs,dgt,dgz,
      zero_mul,mul_zero,zero_add,sub_zero]
  have nk : -(2*j.t^2)≠0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ h.pair.nt))
  have w : Regular ι j.t (2*j.t*j.gs) :=
    (Regular.of_mem (ι.range.mul_mem ⟨2,map_ofNat _ _⟩ ht)).mul hs
  have dw : δ (-(2*j.t^2)*j.turn a b)=0 := by
    rw [prodD d,d.neg,prodD d,two d,pow_two,prodD d,dt,v]
    ring
  exact (mul_eq_zero.mp (pole h.safe h.pair.nt (h.pair.relation f u eq) dt dw
    (r.add w ht))).resolve_left nk
end Top
end
end Three.ZPlane
