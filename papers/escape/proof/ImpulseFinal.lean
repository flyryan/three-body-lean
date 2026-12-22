import ImpulseSample

/-! State derivatives, for any twelve distinct shifts or eleven with a base observation. -/
namespace Three.Impulse
noncomputable section
open Polynomial
variable {p q r : Datum} {a b c : Variation}

def reading (p : Datum) (s : ℝ) : ℝ := p.w * (2 * (s + p.d)) / base p s

def Varies (x : ℝ → Datum) (a : Variation) : Prop :=
  HasDerivAt (fun t => (x t).d) a.d 0 ∧ HasDerivAt (fun t => (x t).h) a.h 0 ∧
  HasDerivAt (fun t => (x t).w) a.w 0

variable {x y z : ℝ → Datum}

theorem variation (hx : Varies x a) (s : ℝ) :
    HasDerivAt (fun t => reading (x t) s) (change (x 0) a s) 0 := by
  have hu := hx.1.const_add s
  have hv := (hu.pow 2).add hx.2.1
  have hw := hx.2.2.mul (hu.const_mul 2)
  have h := hw.div hv (base_pos (x 0) s).ne'
  convert! h using 1
  norm_num [change, base, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, mul_assoc]

def observed (x y z : ℝ → Datum) (s t : ℝ) :=
  reading (x t) s + reading (y t) s + reading (z t) s

theorem observe (hx : Varies x a) (hy : Varies y b) (hz : Varies z c) (s : ℝ)
    (h : HasDerivAt (observed x y z s) 0 0) :
    change (x 0) a s + change (y 0) b s + change (z 0) c s = 0 :=
  (((variation hx s).add (variation hy s)).add (variation hz s)).unique h

theorem read (hpq : distinct (x 0) (y 0)) (hpr : distinct (x 0) (z 0))
    (hqr : distinct (y 0) (z 0)) (hx : Varies x a) (hy : Varies y b) (hz : Varies z c)
    {s : Fin 12 → ℝ} (hinj : Function.Injective s)
    (h : ∀ i, HasDerivAt (observed x y z (s i)) 0 0) :
    zero a ∧ zero b ∧ zero c :=
  twelve hpq hpr hqr hinj (fun i => observe hx hy hz _ (h i))

theorem with_base (hpq : distinct (x 0) (y 0)) (hpr : distinct (x 0) (z 0))
    (hqr : distinct (y 0) (z 0)) (hx : Varies x a) (hy : Varies y b) (hz : Varies z c)
    {s : Fin 11 → ℝ} (hinj : Function.Injective s)
    (hw : HasDerivAt (fun t => (x t).w + (y t).w + (z t).w) 0 0)
    (h : ∀ i, HasDerivAt (observed x y z (s i)) 0 0) :
    zero a ∧ zero b ∧ zero c :=
  eleven hpq hpr hqr hinj (((hx.2.2.add hy.2.2).add hz.2.2).unique hw)
    (fun i => observe hx hy hz _ (h i))

end
end Three.Impulse
