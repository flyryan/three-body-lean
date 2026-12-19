module

public import Tilt.Small
public import Tilt.Clean

/-! The only competing regular contribution would have to vanish one order too fast. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place
variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R w a b c : F} {K : ℝ} {r u : P.k} {n : ℤ} {i j k : Edge F}

theorem Law.small_competition (l : Law D R w K a b c) (g : Ground P) (s : P.Ram D)
    (hr : P.At R (2*n) r) (nr : r ≠ 0) (hn : 0 < n) (he : 3*n ≤ s.e)
    (ha : P.At (a-b) (-3*n) u) (nu : u ≠ 0) (hb : P.At b (-3*n) 0) :
    s.e=4*n ∧ P.Bound c n := by
  have h := g.singular K s hr (by omega)
  have nd := s.dd_ne (n:=2*n) (by omega) (by omega) nr
  have hw := l.eq₂ ha h nd (q:=2*s.e-5*n) (by omega)
  have nw := div_ne_zero (mul_ne_zero (by norm_num : (8:P.k) ≠ 0) nu) nd
  have e := l.balance g s hr hw (by omega) (hb.shift (by omega))
  rw [mul_zero,add_zero] at e
  have np : ((2*s.e-5*n:ℤ) : P.k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have eq := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right nw)).resolve_left
    (mul_ne_zero (mul_ne_zero nr (pow_ne_zero _ s.nz)) np)
  push_cast at eq
  have h₁ : (s.e:P.k) = 4*n := by linear_combination eq/2
  have h₂ : s.e = 4*n := by exact_mod_cast h₁
  have hc := (hw.mul (s.d hr)).flip l.spin
  have h₃ : P.At (3:F) 0 3 := by simpa using P.nat 3
  have h₈ : P.At (8:F) 0 8 := by simpa using P.nat 8
  exact ⟨h₂, ((hc.of_div h₃ (by norm_num)).divMul h₈ (by norm_num) (q:=n) (by omega)).bound⟩

theorem Motion.small_error (l : Motion D R w K i j k) (g : Ground P) (s : P.Ram D)
    (p : Clean P j) (q : Clean P k) (hr : P.At R (2*n) r) (hn : 0 < n)
    (he : s.e=4*n) (hi : P.At i.c n u) (hc : P.Bound (i.c+j.c+k.c) n) :
    P.At (i.c+j.c+k.c) n u := by
  have h := hc.sub hi.bound
  rw [show (i.c+j.c+k.c)-i.c = j.c+k.c by ring] at h
  have dr := (s.d hr).bound
  have hr₀ := hr.bound.weaken (m:=0) (by omega)
  have dj := p.der_c g l.second l.law.kill (by omega) hr₀ dr
  have dk := q.der_c g l.third l.law.kill (by omega) hr₀ dr
  have dx := dj.add dk
  rw [← map_add] at dx
  have hh := s.intBound (h.down (m:=0) hn) dx
  rw [add_assoc]
  exact hi.add0 (hh.down (by omega))

end Tilt
