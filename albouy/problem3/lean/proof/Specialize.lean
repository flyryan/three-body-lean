import PhysicalData

/-! Evaluation on the distance cover. A relation between the six Cartesian
coordinates and the distance units must be a consequence of the three
squared lengths. We prove the universal property, allowing targets with
zero divisors. The first projection in the construction is into the actual
field of real germs. -/
namespace Three.RealPhase
noncomputable section
open SquareClasses MvPolynomial
variable {T : Type*} [CommRing T]

namespace Graph

def Sound (S : Subring (K × T)) := ∀ w ∈ S, w.1=0 → w.2=0
def Fixed (S : Subring (K × T)) (σ : K →+* K) := ∀ w ∈ S, σ w.1=w.1

variable {S : Subring (K × T)} {r : K × T} {σ : K →+* K}

lemma extend_fixed (f : Fixed S σ) (e : σ r.1=r.1) (h : r*r∈S) :
    Fixed (root S r h) σ := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  change σ (a.1+b.1*r.1) = a.1+b.1*r.1
  rw [map_add,map_mul,e,f a ha,f b hb]

lemma extend_sound (s : Sound S) (f : Fixed S σ) (e : σ r.1= -r.1)
    (n : r.1≠0) (h : r*r∈S) : Sound (root S r h) := by
  rintro _ ⟨a,ha,b,hb,rfl⟩ z
  change a.1 + b.1*r.1 = 0 at z
  have z' := congrArg σ z
  rw [map_add,map_zero,map_mul,f a ha,f b hb,e] at z'
  have bz : b.1=0 := by
    apply mul_right_cancel₀ n
    apply mul_left_cancel₀ (show (2:K)≠0 by norm_num)
    linear_combination z - z'
  rw [bz,zero_mul,add_zero] at z
  change a.2+b.2*r.2 = 0
  rw [s a ha z,s b hb bz,zero_mul,zero_add]

def fractions (S : Subring (K × T)) : Subring (K × T) where
  carrier := {u | ∃ v∈S, IsUnit v.2 ∧ u*v∈S}
  zero_mem' := ⟨1,S.one_mem,isUnit_one,by simp⟩
  one_mem' := ⟨1,S.one_mem,isUnit_one,by simp⟩
  neg_mem' := by
    rintro a ⟨u,hu,i,k⟩
    exact ⟨u,hu,i,by rw [neg_mul];exact S.neg_mem k⟩
  mul_mem' := by
    rintro a b ⟨u,hu,i,k⟩ ⟨v,hv,j,l⟩
    exact ⟨u*v,S.mul_mem hu hv,i.mul j,by rw [mul_mul_mul_comm];exact S.mul_mem k l⟩
  add_mem' := by
    rintro a b ⟨u,hu,i,k⟩ ⟨v,hv,j,l⟩
    refine ⟨u*v,S.mul_mem hu hv,i.mul j,?_⟩
    rw [show (a+b)*(u*v)=a*u*v+b*v*u by ring]
    exact S.add_mem (S.mul_mem k hv) (S.mul_mem l hu)

lemma included : S≤fractions S :=
  fun a h => ⟨1,S.one_mem,isUnit_one,by rwa [mul_one]⟩
lemma inverse {x : K} {y : Tˣ} (h : (x,(y:T))∈S) (n : x≠0) :
    (x⁻¹,(↑y⁻¹:T))∈fractions S := by
  refine ⟨_,h,y.isUnit,?_⟩
  have eq : (x⁻¹,(↑y⁻¹:T))*(x,(y:T))=1 :=
    Prod.ext (inv_mul_cancel₀ n) (Units.inv_mul y)
  rw [eq];exact S.one_mem
lemma sound_fractions (s : Sound S) : Sound (fractions S) := by
  rintro a ⟨u,_,i,k⟩ z
  apply i.mul_right_cancel
  rw [zero_mul]
  exact s _ k (by change a.1*u.1=0;rw [z,zero_mul])

def fst (S : Subring (K × T)) : Subring K where
  carrier := {x | ∃ y : T, (x,y)∈S}
  zero_mem' := ⟨0,S.zero_mem⟩
  one_mem' := ⟨1,S.one_mem⟩
  neg_mem' := by rintro _ ⟨y,h⟩;exact ⟨-y,S.neg_mem h⟩
  add_mem' := by rintro _ _ ⟨y,h⟩ ⟨z,k⟩;exact ⟨y+z,S.add_mem h k⟩
  mul_mem' := by rintro _ _ ⟨y,h⟩ ⟨z,k⟩;exact ⟨y*z,S.mul_mem h k⟩

lemma lift (s : Sound S) (inc : domain≤fst S) :
    ∃ φ : domain →+* T, ∀ a b, (a.val,b)∈S → φ a=b := by
  have all (a : domain) : ∃ b, (a.val,b)∈S := inc a.property
  choose f hf using all
  have uniq (a : domain) (b : T) (h : (a.val,b)∈S) : f a=b :=
    sub_eq_zero.mp (s _ (S.sub_mem (hf a) h) (sub_self _))
  let φ : domain →+* T :=
    { toFun := f
      map_zero' := uniq _ _ S.zero_mem
      map_one' := uniq _ _ S.one_mem
      map_add' := fun a b => uniq _ _ (S.add_mem (hf a) (hf b))
      map_mul' := fun a b => uniq _ _ (S.mul_mem (hf a) (hf b)) }
  exact ⟨φ,uniq⟩

end Graph
end
end Three.RealPhase
