module
public import Taylor
public import ThreeBody.SpaceFlyoutCoulombImpactProgEngine

/-! # Arithmetic with the Gram matrix at a binary contact
No division by a mass difference, a distance between the two roots of the
side equation, a spin, or a Gram determinant occurs in this calculation. -/

@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Gram

open Program (Input)
open scoped RealInnerProductSpace

variable {K : Type} [Field K]

/-- Coordinates in the formal span of U, V and W. -/
abbrev Vec (K : Type) := K × K × K
abbrev x₀ : Vec K := (1,0,0)
abbrev y₀ : Vec K := (0,1,0)
abbrev y₃ : Vec K := (0,0,1)

def dot (p : Input K) (v w : Vec K) :=
  v.1*(w.1 + p.z*w.2.1 + p.y*w.2.2) +
  v.2.1*(p.z*w.1 + w.2.1 + p.p*w.2.2) +
  v.2.2*(p.y*w.1 + p.p*w.2.1 + p.V*w.2.2)

/-- Mean and slope are the two coordinates of a reciprocal in the algebra
with generator t satisfying t² = r − wt. -/
structure Cell (K : Type) where
  x : Vec K
  y : Vec K
  inv : K
  mean : K
  slope : K

abbrev Series (K : Type) := ℕ → Cell K

def start : Cell K := ⟨x₀,y₀,1,1,0⟩

def lag (d : ℕ) (a : ℕ → K) (n : ℕ) := if d≤n then a (n-d) else 0

def sum {α : Type} [AddCommMonoid α] (f : ℕ → α) : ℕ → α
  | 0 => 0
  | n+1 => sum f n + f n

lemma sum_eq {α : Type} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    sum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,Finset.sum_range_succ]

def contraction (p : Input K) (x y : ℕ → Vec K) (n : ℕ) :=
  sum (fun i => dot p (x i) (y (n-i))) (n+1)

def adjust (a b : ℕ → K) (n : ℕ) :=
  sum (fun i => (2*n+((i:K)+1))*a (i+1)*b (n-(i+1))) (n-1)

def distant (p : Input K) (t : Series K) :=
  lag 6 (fun i => -9*p.h*((t i).mean-p.w*(t i).slope))

def tilt (p : Input K) (t : Series K) :=
  lag 4 (fun i => -9*p.h*(t i).slope)

def centre (p : Input K) (t : Series K) (i : ℕ) :=
  ((if i=0 then 2 else 0)-2*(t i).inv)+distant p t i

def recoil (p : Input K) (t : Series K) :=
  lag 8 (fun i => -9*p.g*p.r*(t i).slope)

def externalForce (p : Input K) (t : Series K) :=
  lag 6 (fun i => -9*p.g*(t i).mean)

def left (p : Input K) (t : Series K) (n : ℕ) :=
  if n=2 then (p.a/2) • (t 0).x else
    let x := fun i => (t i).x
    let y := fun i => (t i).y
    let H := distant p t
    let T := tilt p t
    let C := centre p t
    let B := sum (fun i => dot p (x (i+1)) (x (n-(i+1)))) (n-1)
    let A := adjust (contraction p x x) (fun i => (t i).inv) n/n + H n
    let F := ((3*B+A) • x 0 +
              sum (fun i => C (i+1) • x (n-(i+1))) (n-1)) +
              (T n • y 0 + sum (fun i => T (i+1) • y (n-(i+1))) (n-1))
    let d := (n:K)*(n+1)
    d⁻¹ • F + (6*dot p (x 0) F / (d*(d-6))) • x 0

def right (p : Input K) (t : Series K) (n : ℕ) :=
  if n=3 then y₃ else
    let B := recoil p t
    let O := externalForce p t
    let F := sum (fun i => B i • (t (n-i)).x) (n+1) +
             sum (fun i => O i • (t (n-i)).y) (n+1)
    ((n:K)*(n-3))⁻¹ • F

def reciprocals (p : Input K) (t : Series K) (n : ℕ) : Cell K :=
  let x := fun i => (t i).x
  let y := fun i => (t i).y
  let a := contraction p x x
  let b := contraction p x y
  let c := contraction p y y
  let Q := fun i => c i + p.r*lag 4 a i
  let D := fun i => 2*lag 2 b i - p.w*lag 4 a i
  let M := fun i => (t i).mean
  let N := fun i => (t i).slope
  let L := adjust D N n
  ⟨x n, y n,
    -(3/2:K)*a n-adjust a (fun i => (t i).inv) n/(2*n),
    -(3/2:K)*Q n-(adjust Q M n+p.r*L)/(2*n),
    -(3/2:K)*D n-(adjust Q N n+adjust D M n-p.w*L)/(2*n)⟩

def step (p : Input K) (t : Series K) (n : ℕ) :=
  let z : Cell K := ⟨left p t n, right p t n, 0,0,0⟩
  reciprocals p (fun i => if i=n then z else t i) n

/-- Store a completed row once, including the inverse cubes. -/
def table (a : Array (Cell K)) : Series K := fun i => a[i]?.getD start

def fill (p : Input K) : ℕ → Array (Cell K)
  | 0 => #[start]
  | n+1 =>
    let t := fill p n
    t.push (step p (table t) (n+1))

def batch (p : Input K) (n : ℕ) := table (fill p n)

lemma length (p : Input K) (n : ℕ) : (fill p n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fill,Array.size_push,ih]

lemma extend (p : Input K) (n : ℕ) :
    batch p (n+1) = fun i => if i=n+1 then step p (batch p n) (n+1) else batch p n i := by
  funext i
  simp only [batch,fill,table,Array.getElem?_push,length]
  split <;> rfl

def read (p : Input K) (t : Series K) (n : ℕ) :=
  let x := fun i => (t i).x
  let y := fun i => (t i).y
  p.I*contraction p y y n + p.Λ*lag 4 (contraction p x x) n

def coefficient (p : Input K) (n : ℕ) := read p (batch p n) n

open TaylorVector (Entry Table scalar)

variable {p : Input K} {φ : K →+* ℝ} {F : Vec K →ₛₗ[φ] E} {m : Constants}

/-- A realization need not be injective. -/
structure Realizes (p : Input K) (m : Constants) (φ : K →+* ℝ) (F : Vec K →ₛₗ[φ] E) : Prop where
  split : m.b + m.c=1
  h : φ p.h=m.pressure
  g : φ p.g=m.g
  r : φ p.r=m.mix
  w : φ p.w=m.shift
  gram : ∀ x y, φ (dot p x y)=⟪F x,F y⟫

def value (φ : K →+* ℝ) (d : ℝ) (s : Cell K) := φ s.mean + d*φ s.slope

def lift (m : Constants) (F : Vec K →ₛₗ[φ] E) (s : Cell K) : Entry :=
  ⟨F s.x,F s.y,φ s.inv,value φ (m.c*m.k) s,value φ (-m.b*m.k) s⟩

def image (m : Constants) (F : Vec K →ₛₗ[φ] E) (t : Series K) : Table :=
  fun i => lift m F (t i)

lemma cast_lag (φ : K →+* ℝ) (n d : ℕ) (s : ℕ → K) :
    φ (lag d s n)=offset d (fun i => φ (s i)) n := by
  simp only [lag,offset,apply_ite φ,map_zero]

lemma cast_adjust (φ : K →+* ℝ) (n : ℕ) (a b : ℕ → K) :
    φ (adjust a b n)=correction (fun i => φ (a i)) (fun i => φ (b i)) n := by
  simp only [adjust,sum_eq,correction,map_sum,map_add,map_mul,map_natCast,map_one,map_ofNat]

/-- Evaluation in K[t]/(t² + wt − r) commutes with the inverse-cube recurrence. -/
lemma root {d : ℝ} (hd : d^2=m.mix-m.shift*d) (r : Rows) (M N : Coeff) (n : ℕ) :
    -(3/2:ℝ)*r.sqMean m n-(correction (r.sqMean m) M n+
      m.mix*correction (r.sqDiff m) N n)/(2*n) +
    d*(-(3/2:ℝ)*r.sqDiff m n-(correction (r.sqMean m) N n+
      correction (r.sqDiff m) M n-m.shift*correction (r.sqDiff m) N n)/(2*n)) =
      TaylorVector.inverseStep (r.side d) (fun i => M i+d*N i) n := by
  have c : correction (r.side d) (fun i => M i+d*N i) n =
      correction (r.sqMean m) M n+m.mix*correction (r.sqDiff m) N n +
        d*(correction (r.sqMean m) N n+correction (r.sqDiff m) M n-
        m.shift*correction (r.sqDiff m) N n) := by
    simp only [correction, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [r.interpolate m d hd]
    linear_combination ((2*(n:ℝ)+(i+1))*r.sqDiff m (i+1)*N (n-(i+1)))*hd
  rw [TaylorVector.inverseStep,c,r.interpolate m d hd]
  ring

namespace Realizes
variable (h : Realizes p m φ F)
include h

lemma dot_series (v w : ℕ → Vec K) (n : ℕ) :
    φ (contraction p v w n)=TaylorVector.pairing (fun i => F (v i)) (fun i => F (w i)) n := by
  simp only [contraction,sum_eq,map_sum,h.gram,TaylorVector.pairing]

lemma mean (t : Series K) (i : ℕ) :
    φ (t i).mean=(scalar (image m F t)).mean m i := by
  simp only [Rows.mean,scalar,image,lift,value]
  linear_combination -(φ (t i).mean)*h.split

lemma slope (t : Series K) (i : ℕ) :
    (scalar (image m F t)).s i-(scalar (image m F t)).q i = -m.k*φ (t i).slope := by
  simp only [scalar,image,lift,value]
  linear_combination -(m.k*φ (t i).slope)*h.split

lemma cast_H (t : Series K) (n : ℕ) :
    φ (distant p t n)=
      offset 6 (fun i => (-9*m.h*m.k)*(m.b*(scalar (image m F t)).s i+
        m.c*(scalar (image m F t)).q i)) n := by
  rw [distant,cast_lag]
  simp only [offset]
  split
  · rw [map_mul,map_mul,map_neg,map_ofNat,map_sub,map_mul,h.h,h.w]
    simp only [scalar,image,lift,value,Constants.pressure,Constants.shift]
    linear_combination 9*m.h*m.k*(φ (t (n-6)).mean-(m.b-m.c)*m.k*φ (t (n-6)).slope)*h.split
  · rfl

lemma cast_C (t : Series K) (n : ℕ) :
    φ (centre p t n)=(scalar (image m F t)).coreF m n := by
  simp only [centre,map_add,map_sub,apply_ite φ,map_ofNat,map_zero,map_mul,h.cast_H,Rows.coreF,
    constant,scalar,image,lift]

lemma cast_T (t : Series K) (n : ℕ) :
    φ (tilt p t n)=(scalar (image m F t)).tiltF m n := by
  rw [tilt,cast_lag,Rows.tiltF]
  simp only [offset]
  split
  · rw [map_mul,map_mul,map_neg,map_ofNat,h.h,Constants.pressure,h.slope]
    ring
  · rfl

lemma cast_B (t : Series K) (n : ℕ) :
    φ (recoil p t n)=(scalar (image m F t)).recoilF m n := by
  rw [recoil,cast_lag,Rows.recoilF]
  simp only [offset]
  split
  · rw [map_mul,map_mul,map_mul,map_neg,map_ofNat,h.g,h.r,Constants.mix,h.slope]
    ring
  · rfl

lemma cast_O (t : Series K) (n : ℕ) :
    φ (externalForce p t n)=(scalar (image m F t)).outerF m n := by
  rw [externalForce,cast_lag,Rows.outerF]
  simp only [offset]
  split
  · rw [map_mul,map_mul,map_neg,map_ofNat,h.g,h.mean]; rfl
  · rfl

lemma cast_right (t : Series K) (n : ℕ) :
    F (right p t n) = TaylorVector.far m (F y₃) (image m F t) n := by
  simp only [right,TaylorVector.far,TaylorVector.farStep,apply_ite F,map_smulₛₗ,
    map_inv₀,map_mul,map_sub,map_natCast,map_ofNat,map_add,sum_eq,map_sum,h.cast_B,h.cast_O,
    TaylorVector.product]
  rfl

lemma cast_left (t : Series K) (n : ℕ) :
    F (left p t n) = TaylorVector.close m (φ p.a) (image m F t) n := by
  simp only [left,TaylorVector.close,TaylorVector.innerStep,apply_ite F,map_smulₛₗ,
    map_inv₀,map_mul,map_sub,map_natCast,map_ofNat,map_add,map_one,map_div₀,cast_adjust,
    h.dot_series,h.gram,sum_eq,map_sum,h.cast_T,h.cast_H,h.cast_C,
    TaylorVector.recover,TaylorVector.force,TaylorVector.cross,TaylorVector.inside,Rows.low]
  rfl

lemma cast_side (t : Series K) {d : ℝ} (hd : d^2=m.mix-m.shift*d) (n : ℕ) :
    value φ d (reciprocals p t n) =
      TaylorVector.inverseStep ((scalar (image m F t)).side d) (fun i => value φ d (t i)) n := by
  unfold value
  rw [← root hd (scalar (image m F t)) (fun i => φ (t i).mean) (fun i => φ (t i).slope)]
  simp only [reciprocals,map_neg,map_div₀,map_mul,map_ofNat,map_sub,map_add,map_natCast,
    cast_adjust,cast_lag,h.dot_series,h.r,h.w,Rows.sqMean,Rows.sqDiff]
  rfl

lemma cast_inverse (t : Series K) (n : ℕ) :
    lift m F (reciprocals p t n) =
      let r := scalar (image m F t)
      ⟨F (t n).x,F (t n).y,TaylorVector.inverseStep r.a r.p n,
       TaylorVector.inverseStep (r.side (m.c*m.k)) r.q n,
       TaylorVector.inverseStep (r.side (-m.b*m.k)) r.s n⟩ := by
  rw [lift,h.cast_side _ (by rw [Constants.mix,Constants.shift];ring),
     h.cast_side _ (by rw [Constants.mix,Constants.shift];ring)]
  simp only [reciprocals,map_neg,map_div₀,map_mul,map_ofNat,map_sub,map_natCast,
    cast_adjust,h.dot_series,TaylorVector.inverseStep]
  rfl

lemma cast_step (t : Series K) (n : ℕ) :
    lift m F (step p t n) =
    TaylorVector.advance m (φ p.a) (F y₃) (image m F t) n := by
  let a : Cell K := ⟨left p t n,right p t n,0,0,0⟩
  have e : image m F (fun i => if i=n then a else t i) =
      fun i => if i=n then
        ⟨TaylorVector.close m (φ p.a) (image m F t) n,
         TaylorVector.far m (F y₃) (image m F t) n,0,0,0⟩ else image m F t i := by
    funext i
    rw [image]
    split
    · simp only [a,lift,h.cast_left,h.cast_right,value,map_zero,mul_zero,add_zero]
    · rfl
  rw [step,h.cast_inverse,e]
  simp only [ite_true,h.cast_left,h.cast_right,TaylorVector.advance]

lemma cast_batch (n : ℕ) :
    image m F (batch p n) =
      TaylorVector.build m (φ p.a) (F x₀) (F y₀) (F y₃) n := by
  induction n with
  | zero =>
    funext i
    have t : batch p 0 i=start := by cases i <;> rfl
    rw [image,TaylorVector.build]
    simp only [t,start,lift,value,map_one,map_zero,mul_zero,add_zero]
  | succ n ih =>
    rw [extend,TaylorVector.build,← ih]
    funext i
    rw [image]
    split
    · exact h.cast_step _ _
    · rfl

lemma cast_read (t : Series K) (n : ℕ) :
    φ (read p t n) = signal (φ p.I) (φ p.Λ) (scalar (image m F t)) n := by
  simp only [read,map_add,map_mul,cast_lag,h.dot_series,signal]
  rfl

end Realizes

/-- Evaluation of formal coordinates in the three physical vectors. -/
noncomputable def coords (φ : K →+* ℝ) (U V W : E) : Vec K →ₛₗ[φ] E where
  toFun x := φ x.1 • U + φ x.2.1 • V + φ x.2.2 • W
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]; abel
  map_smul' a x := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul,smul_add,smul_smul]

lemma gram_eq {U V W : E} (hU : ‖U‖=1) (hV : ‖V‖=1)
    (hz : φ p.z=⟪U,V⟫) (hy : φ p.y=⟪U,W⟫)
    (hp : φ p.p=⟪V,W⟫) (hv : φ p.V=‖W‖^2) (x y : Vec K) :
    φ (dot p x y)=⟪coords φ U V W x,coords φ U V W y⟫ := by
  change _ = ⟪φ x.1 • U + φ x.2.1 • V + φ x.2.2 • W,φ y.1 • U + φ y.2.1 • V + φ y.2.2 • W⟫
  simp only [dot,map_add,map_mul,hz,hy,hp,hv,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hU,hV,
    real_inner_comm U V,real_inner_comm U W,real_inner_comm V W]
  ring

noncomputable def interpret (φ : K →+* ℝ) (p : Input K) : Data :=
  ⟨φ p.I, φ p.Λ, φ p.z, φ p.p, φ p.y, φ p.V, φ p.a, φ p.g, φ p.h, φ p.w, φ p.r⟩

open Burrau
open Ejection (jacobi)
open Flyout (innerMass outerMass)
open RadialPhase (instant)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3}
variable {e τ ℓ R : ℝ} {d : E} {X Y : ℝ → E} {n N : ℕ}

lemma realize (l : Frame M e D f τ d ℓ R X Y)
    (hi : snapshot M ℓ (instant M e f τ) (jacobi M f τ) (deriv (jacobi M f) τ) d=interpret φ p) :
    φ p.I=outerMass M*R^2 ∧ φ p.Λ=innerMass M*ℓ^2 ∧ φ p.a=9*instant M e f τ/(5*ℓ^2) ∧
    Realizes p (constants M ℓ R) φ
      (coords φ d (R⁻¹ • jacobi M f τ) (R⁻¹ • deriv (jacobi M f) τ)) := by
  rw [snapshot_eq _ _ _ _ _ l.positive l.radius_pos,←l.radius] at hi
  simp only [data,interpret,Data.mk.injEq] at hi
  obtain ⟨hI,hΛ,hz,hp,hy,hv,ha,hg,hh,hw,hr⟩ := hi
  refine ⟨hI.symm,hΛ.symm,ha.symm,Flyout.split M,hh.symm,hg.symm,hr.symm,hw.symm,?_⟩
  apply gram_eq l.unit
  · rw [←l.y₀,l.outer_unit]
  · rw [←hz,initial,real_inner_smul_right,real_inner_comm d,div_eq_inv_mul]
  · simp only [←hy,initial,real_inner_smul_right,real_inner_comm d]
    ring
  · rw [← hp,initial,real_inner_smul_right,real_inner_smul_left]
    ring
  · rw [← hv,initial,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring

def size (p : Input K) (N n : ℕ) := read p (batch p N) n

theorem in_frame (l : Frame M e D f τ d ℓ R X Y)
    (hi : snapshot M ℓ (instant M e f τ) (jacobi M f τ) (deriv (jacobi M f) τ) d=interpret φ p)
    (hn : n≤N) : φ (size p N n) = term (chart (inertiaAt M f) τ) n := by
  obtain ⟨hI,hΛ,ha,h⟩ := realize l hi
  have hb := TaylorVector.generated l N
  have hc : TaylorVector.Before (n+1) _ _ := fun i (hi : i<n+1) => hb i (by omega)
  rw [size,h.cast_read,h.cast_batch,hI,hΛ,ha,l.expansion]
  simp only [coords,LinearMap.coe_mk,AddHom.coe_mk,x₀,y₀,y₃,
    map_one,map_zero,one_smul,zero_smul,zero_add,add_zero]
  rw [TaylorVector.sense hc,TaylorVector.compare l.ax l.ay]

variable {Q V : Triple3}

/-- All orders, over any field admitting the indicated map to the reals. -/
theorem read_exact (j : Sight M e D f τ d) (hl : ℓ^3=9*gm M/2)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q)
    (hi : snapshot M ℓ (instant M e f τ) (jacobi M f τ)
      (deriv (jacobi M f) τ) d=interpret φ p) (hn : n≤N) :
    φ (size p N n) = term (chart (inertiaAt M f) τ) n := by
  obtain ⟨_,_,l⟩ := normalized j hl H ho
  exact in_frame l hi hn

theorem physical {i : Data} (j : Sight M e D f τ d) (hl : ℓ^3=9*gm M/2)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q)
    (hi : snapshot M ℓ (instant M e f τ) (jacobi M f τ)
      (deriv (jacobi M f) τ) d=i) (hn : n≤N) :
    size (Program.input i) N n = term (chart (inertiaAt M f) τ) n :=
  read_exact (p:=Program.input i) (φ:=RingHom.id ℝ) j hl H ho hi hn

theorem rational {q : Input ℚ} (j : Sight M e D f τ d) (hl : ℓ^3=9*gm M/2)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q)
    (hi : snapshot M ℓ (instant M e f τ) (jacobi M f τ)
      (deriv (jacobi M f) τ) d=interpret (algebraMap ℚ ℝ) q) (hn : n≤N) :
    ((size q N n : ℚ) : ℝ) = term (chart (inertiaAt M f) τ) n :=
  read_exact (p:=q) (φ:=algebraMap ℚ ℝ) j hl H ho hi hn

end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Gram
