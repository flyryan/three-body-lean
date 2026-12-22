import SampleFiniteFinal

/-! Exchange the two variables over any coefficient ring. -/
namespace Three.SampleSwap
noncomputable section
open Polynomial Filter Topology
variable {R : Type} [CommRing R]


def read (φ : R →+* ℝ) (t : ℝ) : Polynomial R →+* ℝ :=
  eval₂RingHom φ t

@[simp] theorem read_C (φ : R →+* ℝ) (t : ℝ) (a : R) :
    read φ t (C a) = φ a := eval₂_C _ _

@[simp] theorem read_X (φ : R →+* ℝ) (t : ℝ) :
    read φ t X = t := eval₂_X _ _

def exchange : Polynomial (Polynomial R) →+* Polynomial (Polynomial R) :=
  eval₂RingHom (eval₂RingHom (C.comp C) X) (C X)

@[simp] theorem exchange_C_C (a : R) : exchange (C (C a)) = C (C a) := by
  show eval₂ (eval₂RingHom (C.comp C : R →+* Polynomial (Polynomial R)) X) (C X) (C (C a)) = _
  rw [eval₂_C]
  exact eval₂_C (C.comp C : R →+* Polynomial (Polynomial R)) X

@[simp] theorem exchange_C_X :
    exchange (C (X : Polynomial R)) = X := by
  show eval₂ (eval₂RingHom (C.comp C : R →+* Polynomial (Polynomial R)) X) (C X) (C X) = _
  rw [eval₂_C]
  exact eval₂_X (C.comp C : R →+* Polynomial (Polynomial R)) X

@[simp] theorem exchange_X :
    exchange (X : Polynomial (Polynomial R)) = C X := eval₂_X _ _

theorem twice (p : Polynomial (Polynomial R)) : exchange (exchange p) = p := by
  have h : exchange.comp exchange = RingHom.id (Polynomial (Polynomial R)) := by
    ext a <;> simp
  exact DFunLike.congr_fun h p

theorem reverse_read (φ : R →+* ℝ) (t y : ℝ) (p : Polynomial (Polynomial R)) :
    read (read φ y) t (exchange p) = read (read φ t) y p := by
  have h : (read (read φ y) t).comp exchange = read (read φ t) y := by
    ext a <;> simp
  exact DFunLike.congr_fun h p

lemma exchange_ne {p : Polynomial (Polynomial R)} (hp : p ≠ 0) : exchange p ≠ 0 := by
  intro e
  apply hp
  rw [←twice p,e,map_zero]

end
end Three.SampleSwap
