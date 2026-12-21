module

public import LineCurve.Selection
public import LineAdapt.Physical

@[expose] public section
namespace LineCurve
noncomputable section
open scoped Matrix Classical
open RealPatch Set Filter MvPolynomial


open LineGuard

/-- The rows of the polynomial evaluation map can have dependencies.
A second evaluation that respects them descends to the image. -/
theorem descend {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : R →+* T) (h : ∀ p, f p=0 → g p=0) :
    ∃ k : f.range →+* T, ∀ p, k (f.rangeRestrict p)=g p := by
  choose b v using f.rangeRestrict_surjective
  have e (p q : R) (u : f.rangeRestrict p=f.rangeRestrict q) : g p=g q := by
    have z : f p=f q:=congrArg Subtype.val u
    exact sub_eq_zero.mp (by rw [←map_sub];exact h _ (by rw [map_sub,z,sub_self]))
  let k : f.range →+* T :=
    { toFun := fun x=>g (b x)
      map_one' := (e _ 1 (by rw [v,map_one])).trans (map_one g)
      map_mul' := fun x y=>(e _ (b x*b y) (by rw [v,map_mul,v,v])).trans (map_mul g _ _)
      map_zero' := (e _ 0 (by rw [v,map_zero])).trans (map_zero g)
      map_add' := fun x y=>(e _ (b x+b y) (by rw [v,map_add,v,v])).trans (map_add g _ _) }
  exact ⟨k,fun p=>e _ p (v _)⟩

def PlaceTest (n : ℕ) : Prop :=
  ∀ {S : Type} [CommRing S] (f : S →+* ℝ), Function.Injective f →
    ∀ g : S →+* ZMod n, ∃ A : ValuationSubring ℝ, CharP (FieldAt A) n ∧
      ∀ x, g x = 0 → Over A (f x) 0

theorem supply {ι : Type} {n : ℕ} (c : PlaceTest n) (x : ι→ℝ) (y : ι→ℕ)
    (h : ∀ p : MvPolynomial ι ℤ, aeval x p=0 → aeval (fun i=> (y i : ZMod n)) p=0) :
    ∃ A : ValuationSubring ℝ, CharP (FieldAt A) n ∧ ∀ i, Over A (x i) (y i) := by
  let f:=(aeval x : MvPolynomial ι ℤ →ₐ[ℤ] ℝ).toRingHom
  let g:=(aeval (fun i=> (y i : ZMod n)) : MvPolynomial ι ℤ →ₐ[ℤ] ZMod n).toRingHom
  obtain ⟨k,v⟩:=descend f g h
  obtain ⟨A,t,a⟩:=c f.range.subtype (fun _ _ j=>Subtype.ext j) k
  refine ⟨A,t,fun i=>?_⟩
  have r := a (f.rangeRestrict (X i-(y i : MvPolynomial ι ℤ))) (by rw [v];simp [g])
  change Over A (aeval x (X i-(y i : MvPolynomial ι ℤ))) 0 at r
  simp only [map_sub,aeval_X,map_natCast] at r
  simpa only [sub_add_cancel,zero_add] using r.add (Over.nat (y i))

end

end LineCurve
