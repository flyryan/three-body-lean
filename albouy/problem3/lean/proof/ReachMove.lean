import ReachLink

/-! Generic motion on a kinetic sphere and specialization including a zero radius. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {κ : Link (φ.comp sc) (RingHom.id ℝ)} {u : Triple} {e : V ℝ} {N : V E}
  {O T : Idx → E} {o w : Point} {z : ℝ}


open MvPolynomial

lemma move [LinearOrder E] [IsStrictOrderedRing E] (d : Ruler.At m h ℓ S φ)
    (n : ¬algebraicRates S) (t : Tight φ)
    (z : Same m φ U) {f : CartesianRing} (j : f∈cartEquations S) :
    eval₂ (φ.comp sc) (Sum.elim U (φ ∘ position)) f=0 := by
  have e : RingHom.ker φ≤RingHom.ker (Sphere.insert φ U) := by
    by_cases y : U=φ ∘ velocity
    · rw [y,Sphere.initial]
    have i : spin m (φ.comp sc) (φ ∘ position) (U-φ ∘ velocity)=0 := by
      rw [spinSub,z.2,sub_self]
    have a := Sphere.generic d n t (sub_ne_zero.mpr y) i
    rwa [Sphere.reach (Oval.positive m (φ.comp sc) (sub_ne_zero.mpr y)).ne' z.1] at a
  have x : cartIn f∈RingHom.ker φ := by
    rw [d.kernel]
    rw [cart_comap d.valid] at j
    exact j
  have h := RingHom.mem_ker.mp (e x)
  rwa [cartRead,Sphere.fixed,Sphere.inserted,Sphere.pos] at h

lemma transfer {f : CartesianRing} (q : κ.vec Q x) (p : κ.vec W w)
    (i : κ.vec O o) (s : κ.rel (a*a) (z*z))
    (v : eval₂ (φ.comp sc) (Sum.elim (a • W+O) Q) f=0)
    (u : eval₂ (φ.comp sc) (Sum.elim ((-a) • W+O) Q) f=0) [CharZero E] :
    eval₂ (RingHom.id ℝ) (Sum.elim (z • w+o) x) f=0 := by
  by_cases n : a=0
  · have e := κ.vanish s (by rw [n,mul_zero])
    have k : z=0 := by rcases mul_eq_zero.mp e with l|l <;>exact l
    rw [n,zero_smul,zero_add] at v
    rw [k,zero_smul,zero_add]
    have l : κ.vec (Sum.elim O Q) (Sum.elim o x) := by
      rintro (j|j)
      · exact i j
      exact q j
    exact κ.vanish (κ.eval l f) v
  exact Place.transfer q p i s n f v u

end
end Three.Reach
