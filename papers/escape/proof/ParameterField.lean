import Separate
import Coordinates
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Algebraic.Defs

/-! A scalar field derivation with the largest possible set of
constants subject to prescribing the derivative of one parameter.
"Maximal" here means maximal by inclusion. The uniqueness test works
even for derivatives with values in a larger field. -/
namespace Three.Parameter
noncomputable section
open Polynomial
variable {K : Type} [Field K] [CharZero K] {η : K}

def Fits (η : K) (B : Set K) (δ : K → K) :=
  Law δ ∧ δ η=1 ∧ ∀ u∈B, δ u=0

lemma first (S : Subring K) (t : Transcendental S η) :
    ∃ δ, Fits η (S:Set K) δ := by
  let J := Jet.fixed S
  have h : J.Admits η 1 := by
    apply J.free_admit
    intro p q a z
    have u : p∈lifts (algebraMap S K) :=
      (lifts_iff_coeff_lifts p).mpr fun i => ⟨⟨_,(a i).1⟩,rfl⟩
    obtain ⟨f,rfl⟩ := (lifts_iff_set_range p).mp u
    rw [eval_map,←aeval_def] at z
    rw [(transcendental_iff.mp t) _ z,Polynomial.map_zero]
  obtain ⟨D,d,u⟩ := (J.adj h).total
  exact ⟨D,d,u _ _ (J.root_pair h),fun a k => u _ _ (J.extend h ⟨k,rfl⟩)⟩

lemma upper (c : Set (Set K)) (sub : ∀ S∈c, ∃ d, Fits η S d)
    (chain : IsChain (· ⊆ ·) c) (ne : c.Nonempty) :
    ∃ S : Set K, (∃ D, Fits η S D) ∧ ∀ T∈c, T⊆S := by
  let rel (x y : K) := ∃ T∈c, ∀ D, Fits η T D → D x=y
  obtain ⟨B,b⟩ := ne
  have both {x y u v} (p : rel x y) (q : rel u v) :
      ∃ T∈c, ∀ D, Fits η T D → D x=y ∧ D u=v := by
    obtain ⟨A,a,r⟩ := p
    obtain ⟨L,l,s⟩ := q
    obtain ⟨T,t,g,h⟩ := chain.directedOn A a L l
    exact ⟨T,t,fun D d => ⟨r D ⟨d.1,d.2.1,fun z k => d.2.2 z (g k)⟩,
      s D ⟨d.1,d.2.1,fun z k => d.2.2 z (h k)⟩⟩⟩
  let J : Jet K :=
    { atPair := rel
      one := ⟨B,b,fun _ d => d.1.one⟩
      add := by
        intro x y u v a k
        obtain ⟨T,t,r⟩ := both a k
        exact ⟨T,t,fun D d => by rw [d.1.add,(r D d).1,(r D d).2]⟩
      mul := by
        intro x y u v a k
        obtain ⟨T,t,r⟩ := both a k
        exact ⟨T,t,fun D d => by rw [prodD d.1,(r D d).1,(r D d).2]⟩
      neg := by
        rintro _ _ ⟨T,t,r⟩
        exact ⟨T,t,fun D d => by rw [d.1.neg,r D d]⟩
      atZero := by
        rintro _ ⟨T,t,r⟩
        obtain ⟨D,d⟩ := sub T t
        exact (r D d).symm.trans d.1.zero }
  obtain ⟨D,d,h⟩ := J.total
  exact ⟨{x | D x=0},⟨D,d,h _ _ ⟨B,b,fun _ v => v.2.1⟩,fun _ u => u⟩,
    fun T t x hx => h _ _ ⟨T,t,fun _ r => r.2.2 x hx⟩⟩

structure Large (η : K) (δ : K → K) : Prop where
  law : Law δ
  one : δ η=1
  maximal : ∀ U : K → K, Law U → U η=1 → (∀ x, δ x=0 → U x=0) → ∀ x, U x=0 → δ x=0

lemma choose (S : Subring K) (t : Transcendental S η) :
    ∃ δ, Large η δ ∧ ∀ x∈S, δ x=0 := by
  let C : Set (Set K) := {B | ∃ δ, Fits η B δ}
  obtain ⟨B,sub,max⟩ := zorn_subset_nonempty C
    (fun c u v w => upper c (fun _ h => u h) v w) (S:Set K) (first S t)
  obtain ⟨δ,d,k,z⟩ := max.prop
  refine ⟨δ,⟨d,k,?_⟩,fun x h => z x (sub h)⟩
  intro U a b e x y
  have h : {f | U f=0}∈C := ⟨U,a,b,fun _ u => u⟩
  exact z x (max.2 h (fun f g => e f (z f g)) y)

variable {E : Type} [Field E] {φ : K →+* E} {D : K → E}

omit [CharZero K] in
def pull (d : Rule φ D) : Jet K where
  atPair x y := D x=φ y
  one := d.one.trans (map_zero φ).symm
  add := by
    intro a b c e u v
    rw [d.add,u,v,map_add]
  neg := by
    intro a b u
    rw [d.neg,u,map_neg]
  mul := by
    intro a b c e u v
    rw [d.mul,u,v,map_add,map_mul,map_mul]
  atZero := by
    intro r u
    exact φ.injective (u.symm.trans (d.zero.trans (map_zero φ).symm))

theorem Large.determined {δ : K → K} (d : Large η δ) (v : Rule φ D) (s : D η=0)
    (z : ∀ x, δ x=0 → D x=0) : ∀ x, D x=0 := by
  intro a
  by_contra n
  let c := φ (δ a)/D a
  have u : Rule φ (φ ∘ δ) := d.law.post φ
  let W := u.minus (v.scale c)
  obtain ⟨U,k,w⟩ := (pull W).total
  have y : U η=1 := w _ _ (show φ (δ η)-c*D η=φ 1 by rw [d.one,s,mul_zero,sub_zero])
  have b (x) (e : δ x=0) : U x=0 :=
    w _ _ (show φ (δ x)-c*D x=φ 0 by rw [e,z x e,mul_zero,sub_zero])
  have x : U a=0 := w _ _ (show φ (δ a)-c*D a=φ 0 by
    rw [show c*D a=φ (δ a) from div_mul_cancel₀ _ n,sub_self,map_zero])
  exact n (z _ (d.maximal U k y b _ x))

#print axioms choose
#print axioms Large.determined
end
end Three.Parameter
