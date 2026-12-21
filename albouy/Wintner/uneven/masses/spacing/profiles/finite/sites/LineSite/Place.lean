module

public import LineChart.Physical

@[expose] public section
namespace LineSite
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard


/-! A place of characteristic 31. Only the two sites are prescribed.
The mass ratio, direction and clock scale can all have poles. -/
open IsLocalRing

lemma siteTo {S : Type} [CommRing S] (f : S →+* ℝ) (hf : Function.Injective f)
    (g : S →+* ZMod 31) :
    ∃ A : ValuationSubring ℝ, CharP (FieldAt A) 31 ∧
      ∀ x, g x = 0 → Over A (f x) 0 := by
  let b : S ≃+* f.range :=
    RingEquiv.ofBijective f.rangeRestrict ⟨fun _ _ h=>hf (congrArg Subtype.val h),
      f.rangeRestrict_surjective⟩
  let : Fact (1 < (31:ℕ)) := ⟨by decide⟩
  let h : f.range →+* ZMod 31 := g.comp b.symm.toRingHom
  obtain ⟨A,_,ha⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A:=f.range) (RingHom.ker h) (RingHom.ker_ne_top h)
  have he : ∀ x, g x = 0 → Over A (f x) 0 := by
    intro x hx
    apply Over.from_nonunit
    apply ha
    refine ⟨b x,?_,rfl⟩
    change g (b.symm (b x)) = 0
    rw [b.symm_apply_apply,hx]
  refine ⟨A,?_,he⟩
  have h31 := he (31:ℕ) (by rw [map_natCast];exact CharP.cast_eq_zero _ 31)
  rw [map_natCast] at h31
  exact (CharP.charP_iff_prime_eq_zero (show Nat.Prime 31 by decide)).mpr
    ((Over.nat 31).unique h31)

theorem zeroAt : ∃ A : ValuationSubring ℝ, CharP (FieldAt A) 31 := by
  obtain ⟨A,h,-⟩ := siteTo (Int.castRingHom ℝ) (fun _ _ h=>Int.cast_injective h)
    (Int.castRingHom (ZMod 31))
  exact ⟨A,h⟩

open MvPolynomial in
theorem prescribeAt {ι : Type} {x : ι → ℝ} (hx : AlgebraicIndependent ℚ x)
    (y : ι → ℕ) :
    ∃ A : ValuationSubring ℝ, CharP (FieldAt A) 31 ∧ ∀ i, Over A (x i) (y i) := by
  have hi : AlgebraicIndependent ℤ x :=
    hx.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)
  obtain ⟨A,hA,ha⟩ := siteTo (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] ℝ).toRingHom hi
    (aeval (fun i=> (y i : ZMod 31))).toRingHom
  refine ⟨A,hA,fun i=>?_⟩
  have h := ha (X i - (y i : MvPolynomial ι ℤ)) (by simp)
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, aeval_X, map_natCast] at h
  simpa only [sub_add_cancel,zero_add] using h.add (Over.nat (y i))


abbrev K31 := ZMod 31

instance : Fact (Nat.Prime 31) := ⟨by decide⟩

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 31]

def inject31 (K : Type) [Field K] [CharP K 31] : K31 →+* K := ZMod.castHom (by simp) K

def Falls (A : ValuationSubring ℝ) [CharP (FieldAt A) 31] (x : ℝ) (a : K31) : Prop :=
  Over A x (inject31 (FieldAt A) a)

namespace Falls
variable {x y : ℝ} {a b : K31}

theorem zero : Falls A 0 0 := by unfold Falls;rw [map_zero];exact Over.zero
theorem one : Falls A 1 1 := by unfold Falls;rw [map_one];exact Over.one
theorem nat (n : ℕ) : Falls A n n := by unfold Falls;rw [map_natCast];exact Over.nat n

theorem add (p : Falls A x a) (q : Falls A y b) : Falls A (x+y) (a+b) := by
  unfold Falls
  rw [map_add]
  exact Over.add p q

theorem sub (p : Falls A x a) (q : Falls A y b) : Falls A (x-y) (a-b) := by
  unfold Falls
  rw [map_sub]
  exact Over.sub p q

theorem neg (p : Falls A x a) : Falls A (-x) (-a) := by
  unfold Falls
  rw [map_neg]
  exact Over.neg p

theorem mul (p : Falls A x a) (q : Falls A y b) : Falls A (x*y) (a*b) := by
  unfold Falls
  rw [map_mul]
  exact Over.mul p q

theorem pow (p : Falls A x a) (n : ℕ) : Falls A (x^n) (a^n) := by
  unfold Falls
  rw [map_pow]
  exact Over.pow p n

theorem div (p : Falls A x a) (q : Falls A y b) (h : b ≠ 0) : Falls A (x/y) (a/b) := by
  unfold Falls
  rw [map_div₀]
  exact Over.div p q ((map_ne_zero _).mpr h)

theorem value (p : Falls A x a) (n : ℕ) (h : a=n) : Over A x n := by
  unfold Falls at p
  rwa [h,map_natCast] at p

end Falls


namespace Falls
variable {x y : ℝ} {a b : K31}

theorem nonzero (p : Falls A x a) (e : a≠0) : x≠0 :=
  Over.nonzero p ((map_ne_zero _).mpr e)

theorem eq (p : Falls A x a) (q : Falls A y b) (e : x=y) : a=b :=
  (inject31 (FieldAt A)).injective (Over.eq p q e)

theorem inv (p : Falls A x a) (e : a≠0) : Falls A x⁻¹ a⁻¹ := by
  simpa only [one_div] using Falls.one.div p e

theorem val (p : Falls A x a) (e : a=b) : Falls A x b := e ▸ p

theorem sum {ι : Type} {f : ι→ℝ} {g : ι→K31} (s : Finset ι)
    (h : ∀ i,Falls A (f i) (g i)) : Falls A (∑ i∈s,f i) (∑ i∈s,g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Falls.zero (A:=A)
  | @insert x s e u =>
    simp only [Finset.sum_insert e]
    exact (h x).add u

end Falls

end

end LineSite
