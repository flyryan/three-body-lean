import NullForces

/-! A local obstruction on the projective line. No assumptions about
the lower-order coefficient beyond its allowed poles and derivative. -/
namespace Three.ZPlane
noncomputable section
variable {R E : Type*} [CommRing R] [Field E] [CharZero E]
  {ι : R →+* E} {q : Coordinates E} {a b ρ κ : Fin 3 → E}

structure Tests (q : Coordinates E) (ι : R →+* E) (a b ρ κ : Fin 3 → E) : Prop where
  geom : Geometry q a b ρ κ
  nt : q.t≠0
  ns : q.s≠0
  circle : 1+q.z^2≠0
  nl : ∀ i, a i+b i*q.z≠0
  nm : ∀ i, b i-a i*q.z≠0
  transverse : ∀ i, Transverse ι q.pc ((q.jet 0 0).disk (a i) (b i))
  kr : ∀ i, (κ i)⁻¹∈ι.range
  rr : ∀ i, ρ i∈ι.range
  half : (2:E)⁻¹∈ι.range

def source (q : Coordinates E) (a b ρ κ : Fin 3 → E) (n g : E) :=
  tri fun i => κ i*(q.jet n g).force (a i) (b i)/(ρ i)^3

namespace Tests
variable (t : Tests q ι a b ρ κ) (A : Action ι q.stream q.t ρ)
  {g n h k : E} (fr : (q.jet n g).Free q.stream)
  (reg : Regular ι q.t k) (even : ∀ i, A.σ i h=h)
  (eq : q.stream k=h+source q a b ρ κ n g)
include t A fr reg even eq

lemma side (i : Fin 3) : (q.jet n g).Side q.stream q.pc ι (a i) (b i) := by
  have u := t.geom
  have x := mul_ne_zero (u.nr i) (u.nr i)
  rw [u.square_side i n g] at x
  refine ⟨q.still (u.ca i),q.still (u.cb i),t.nl i,t.nm i,left_ne_zero_of_mul x,
    right_ne_zero_of_mul x,t.transverse i,u.ca i 0,u.cb i 0,?_⟩
  intro d
  have f (i j : Fin 3) : A.σ i (κ j*(q.jet n g).force (a j) (b j))=
      κ j*(q.jet n g).force (a j) (b j) := by
    rw [map_mul,A.preserve (q.still (u.ck j)),A.respect fr (q.still (u.ca j)) (q.still (u.cb j))]
  apply A.response (j:=i) (u.dx i n g) (u.dy i n g) (u.square_side i n g)
    (u.nr i) (t.kr i) (t.rr i) (u.nk i) (q.still (u.ck i)) t.half reg
  · intro j
    rw [mul_assoc,map_mul,map_ofNat,f]
  · rw [mul_assoc]
    exact A.middle f even eq i

theorem barrier [IsDomain R] [WfDvdMonoid R] [Algebra ℚ R]
    (gs : Regular ι q.t (q.ps g)) : n*g=0 := by
  have all := t.side A fr reg even eq
  have h2 := all 2
  rw [t.geom.sa,t.geom.sb] at h2
  exact Top.obstruction fr t.nt t.ns t.geom.det t.circle (all 0) (all 1)
    h2 A.rt gs q.transverse
end Tests
end
end Three.ZPlane
