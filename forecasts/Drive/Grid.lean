module

public import Drive.Root

@[expose] public section
noncomputable section
namespace Drive
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Seven (masses)
open Ephem
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3} {D : Set ℝ}
  {a b c d e k s t T u v l h r p q x y σ ε θ θ₀ : ℝ} {i j : ℕ}

/-- Even slots contain a high point. Odd slots contain a low point. -/
def target (i:ℕ) : ℝ:=π/3-0.0941+i*π

def signAt (i:ℕ) : ℝ:=(-1)^i

def forecast (i:ℕ) := 72+(target i+0.8060134)*1000000/7305105

def boundary (i:ℕ):ℝ:=if i=0 then 72 else forecast i-π*500000/7305105

@[simp] lemma target_even (i:ℕ) : target (2*i)=pivot i:=by
  unfold target pivot
  push_cast
  ring

@[simp] lemma target_odd (i:ℕ) : target (2*i+1)=pivot (i+1)-π:=by
  unfold target pivot
  push_cast
  ring

@[simp] lemma sign_even (i:ℕ) : signAt (2*i)=1:=by
  rw [signAt,pow_mul];norm_num

@[simp] lemma sign_odd (i:ℕ) : signAt (2*i+1)= -1:=by
  change (-1:ℝ)^(2*i+1)=_
  rw [pow_succ,←signAt,sign_even,one_mul]

lemma tags (w:Inputs p q) (i:ℕ) : Tag p q (target i) (signAt i):=by
  rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
  · rw [e,←two_mul,target_even,sign_even];exact Tag.top w _
  rw [e,target_odd,sign_odd];exact Tag.bottom w _

@[simp] lemma first_time : boundary 0 = 72:=by simp [boundary]

lemma delay_left (i:ℕ):
    delay (target i) (boundary i)∈Icc (-1.8) (-(π/2)):=by
  rw [boundary]
  split
  · subst i
    unfold delay target
    push_cast
    constructor <;> linarith only [pi_gt_d20,pi_lt_d20]
  unfold delay forecast
  constructor <;> linarith only [pi_lt_d20]

lemma delay_right (i:ℕ):delay (target i) (boundary (i+1))=π/2:=by
  rw [boundary,ite_eq_right (Nat.succ_ne_zero i)]
  unfold delay forecast target
  push_cast
  ring

lemma increasing : StrictMono boundary:=by
  apply strictMono_nat_of_lt_succ
  intro i
  have a:=(delay_left i).2
  have b:=delay_right i
  unfold delay at a b
  linarith only [a,b,pi_pos]

lemma end_time : boundary 2158 ∈ Ioo 1000 1001:=by
  rw [boundary,ite_eq_right (by decide)]
  unfold forecast target
  push_cast
  constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

lemma forecast_increasing : StrictMono forecast:=by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold forecast target
  push_cast
  linarith only [pi_pos]

lemma central_time (hi:i<2158) (h: |delay (target i) t|≤0.173):
    |t-forecast i|<0.024 ∧ t∈Ioo 72 1000:=by
  have lo:72.2<forecast 0:=by
    unfold forecast target
    push_cast
    linarith only [pi_gt_d20]
  have hi':forecast 2157<999.87:=by
    unfold forecast target
    push_cast
    linarith only [pi_lt_d20]
  have x:|t-forecast i|<0.024:=by
    rw [abs_le,delay] at h
    rw [abs_lt,forecast]
    constructor <;> linarith only [h.1,h.2]
  exact ⟨x,by constructor <;> linarith only [(abs_lt.mp x).1,(abs_lt.mp x).2,lo,hi',
    forecast_increasing.monotone (Nat.zero_le i),forecast_increasing.monotone (show i≤2157 by omega)]⟩

end Drive
