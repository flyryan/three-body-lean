import ConeFree

/-! The leading
linear cofactor is removed using a scalar of the position field.
Time reversal cancels the remaining scalar cofactor. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K : Type} [Field K]

lemma flip_pair {x y : V (Poly K)} (u : WeightV 1 x) (v : WeightV 1 y) :
    flipV (x ⋆₃ y)=x ⋆₃ y := by
  have f (i) : flipV (x i*y i)=x i*y i := by
    rw [map_mul,flip_linear (u i),flip_linear (v i),neg_mul_neg]
  unfold dot3
  rw [map_add,map_add,f,f,f]

lemma reverse_integral {X : Poly K → Poly K} {F p : Poly K}
    (d : Law X) (r : ∀ p, X (flipV p)= -flipV (X p))
    (t : Prime F) (l : flipV F=F) (n : ¬F∣p) {b : K}
    (h : Cofactor X F p (C b)) :
    ¬F∣p*flipV p ∧ F∣X (p*flipV p) := by
  constructor
  · intro bad
    have q := map_dvd flipV ((t.dvd_or_dvd bad).resolve_left n)
    rw [l,flip_flip] at q
    exact n q
  · have q := congrArg (cutEndo l) h
    change cutEndo l (cut F (X p))=cutEndo l (cut F (C b*p)) at q
    rw [cutEndo_at,cutEndo_at,map_mul flipV,flip_C] at q
    apply cut_zero.mp
    unfold Cofactor at h
    rw [prodD d,r,map_add,map_mul,map_mul _ p,map_neg,h,q,map_mul,map_mul];ring

namespace RealPhase.Data
variable (m : Data)

lemma prod_even (c : ℝ) : flipV (m.productLevel c)=m.productLevel c := by
  have e : flipV m.system.energy=m.system.energy := by
    rw [System.energy,map_sub,flip_C,System.kin,map_mul,flip_C,map_add,
      flip_pair (m.system.weight_v _) m.system.weight_first,
      flip_pair (m.system.weight_v _) m.system.weight_second]
  have s : flipV m.square=m.square := flip_pair m.system.weight_ang m.system.weight_ang
  rw [productLevel]
  split
  · exact e
  · rw [map_sub,map_mul,e,s,flip_C]

lemma scaled_cofactor {c : ℝ} {p b : Poly RealPhase.K} {a : RealPhase.K}
    (d : b.totalDegree≤1) (h : Cofactor m.system.flow (m.productLevel c) p b)
    (l : m.system.D (C a)= -(C a*HC 1 b)) :
    Cofactor m.system.flow (m.productLevel c) (C a*p) (C (b.coeff 0)) := by
  unfold Cofactor at *
  let f := cut (m.productLevel c)
  have t := congrArg f (linear_split d)
  rw [map_add] at t
  change f b=f (C (b.coeff 0))+f (HC 1 b) at t
  rw [prodD m.system.flow_law,m.system.flow_C,l,map_add,map_mul,map_mul _ (C a),h]
  change f (-(C a*HC 1 b))*f p+f (C a)*f (b*p)=f (C (b.coeff 0)*(C a*p))
  rw [map_neg,map_mul,map_mul _ b,map_mul _ (C (b.coeff 0)),map_mul _ (C a),t]
  ring

variable {m} {c : ℝ} {J : Ideal (Poly RealPhase.K)}

theorem Candidate.integral (t : m.Candidate c J) :
    ∃ p∈J, ¬m.productLevel c∣p ∧ m.productLevel c∣m.system.flow p := by
  obtain ⟨p,a,b,n,g,d,h,y⟩ := t.leading
  obtain ⟨w,z,l⟩ := cone_linear b (homhc 1 g) y
  have nd : ¬m.productLevel c∣C w*p :=
    fun e => n (((isUnit_iff_ne_zero.mpr z).map C).dvd_mul_left.mp e)
  have r (q : Poly RealPhase.K) : m.system.flow (flipV q)= -flipV (m.system.flow q) :=
    motion_reverse m.system.law m.system.dX (free_coeff m.system.free m.system.dc) _ q
  exact ⟨_,J.mul_mem_right _ (J.mul_mem_left _ a),reverse_integral m.system.flow_law r
    (m.prod_prime c) (m.prod_even c) nd (m.scaled_cofactor d h l)⟩

theorem fifth_integral {h : ℝ} {ℓ : V ℝ} (l : ℓ≠0) (f : m.fifth h ℓ) :
    let c := h*(ℓ ⋆₃ ℓ)
    ∃ J, m.Candidate c J ∧
      ∃ p∈J, ¬m.productLevel c∣p ∧ m.productLevel c∣m.system.flow p := by
  obtain ⟨J,k⟩ := candidate_orbits l f
  exact ⟨J,k,k.integral⟩

#print axioms fifth_integral
end RealPhase.Data
end
end Three
