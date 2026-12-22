import RatioEulerSign

/-! One real scalar multiplies two directed edges at every point. -/
namespace Three.RatioEuler
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler 
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ}


lemma read {d : ℝ} (b : ∀ r∈S,m.Valid r) (k : RingHom.ker φ=equationsOf S)
    (j : φ ∘ RatioVertex.other t position=φ (sc d) • (φ ∘ arm t position)) :
    ∀ r∈S,RatioVertex.other t r.1.pair=d • arm t r.1.pair := by
  rw [←smap,←sub_eq_zero,←map_subv] at j
  intro r i
  have e : observe (relative r) ∘ (RatioVertex.other t position-sc d • arm t position)=0 := by
    funext n
    have p : φ ((RatioVertex.other t position-sc d • arm t position) n)=0:=congrFun j n
    rw [←RingHom.mem_ker,k] at p
    exact p _ (Set.mem_image_of_mem relative i)
  rw [map_subv,smap,arm_scale,other_scale,read_q (b _ i),read_scalar (b _ i),sub_eq_zero] at e
  exact e

def directed (t : Edge) (d : ℝ) := match t with
  | .x => (d-1)⁻¹
  | .y => d-1
  | .z => -d

lemma direction {d : ℝ} {q : Point} (n : d≠1)
    (j : RatioVertex.other t q=d • arm t q) :
    y q=directed t d • x q := by
  cases t
  · change x q+y q=d • y q at j
    change y q=(d-1)⁻¹ • x q
    rw [←smul_right_inj (sub_ne_zero.mpr n),smul_inv_smul₀ (sub_ne_zero.mpr n)]
    rw [sub_smul,one_smul,←j,add_sub_cancel_right]
  · change x q+y q=d • x q at j
    change y q=(d-1) • x q
    rw [sub_smul,one_smul,←j,add_sub_cancel_left]
  · change -y q=d • x q at j
    change y q= -d • x q
    rw [neg_smul,←j,neg_neg]

end
end Three.RatioEuler
