import IsoCoverClean

/-! Checking all finite primes apart from the origin. -/
namespace Three.IsoCover
noncomputable section
open IsoResidue IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H : E} {N : ℕ} {c : ℕ → E} {a b h u v r s w : K}


variable (t : LineField.Chart φ D Z δ)
include t

theorem away (g : Fixed δ a b h u v r s) :
    IsoGlobal.off_zero φ D Z (base φ a b) (φ (C h)+field φ u v r s) := by
  intro p j n
  let R:=atPrime φ j
  let x:=φ (C h)
  let P:=pair φ u v r
  let Q:=pair φ 1 (-1) s
  refine ⟨R.add_mem (image _ _ _) (R.mul_mem (image _ _ _)
    (R.add_mem (image _ _ _) (Locus.inverse t.inj j n))),?_⟩
  change good R D Z (base φ a b) (x+(P+Q))
  by_cases i : p∣X-C u
  · rw [add_left_comm]
    exact at_root t j i g.du g.nz g.baseu g.diff g.width
      ((at_c t u h).add (at_pair t g.left g.right s))
  by_cases l : p∣X-C v
  · rw [add_left_comm,show P=pair φ v u r from flip _ _ _ _]
    exact at_root t j l g.dv g.nz' g.basev g.diff.symm g.width
      ((at_c t v h).add (at_pair t g.left' g.right' s))
  by_cases k : p∣X-C 1
  · rw [add_comm P,add_left_comm]
    exact at_root t j k t.dz.one one_ne_zero g.base1 (by norm_num : (1:K)≠-1) g.altitude
      ((at_c t 1 h).add (at_pair t g.left.symm g.left'.symm r))
  by_cases m : p∣X-C (-1)
  · rw [add_comm P,add_left_comm,show Q=pair φ (-1) 1 s from flip _ _ _ _]
    exact at_root t j m (by rw [t.dz.neg,t.dz.one,neg_zero]) (by norm_num)
      g.base2 (by norm_num : (-1:K)≠1) g.altitude
      ((at_c t (-1) h).add (at_pair t g.right.symm g.right'.symm r))
  exact Or.inl (R.add_mem (image _ _ _) (R.add_mem (regular_pair t j i l r)
    (regular_pair t j k m s)))

theorem nonzero (g : Fixed δ a b h u v r s) :
    φ (C h)+field φ u v r s ≠ 0 := by
  rw [field,add_left_comm]
  exact (at_simple t g.diff g.nz g.width ((at_c t u h).add (at_pair t g.left g.right s))).ne
end
end Three.IsoCover
