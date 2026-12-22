import IsoHullFinal

/-! At every energy the same midpoint arrangement admits an entire pencil of altitude directions. -/
namespace Three.IsoPencil
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial LineLaunch IsoSample IsoDegrees
variable {m : Data} {h t u : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


def denom (m : Data) := m.m₁*m.m₃*(2*m.m₁+m.m₃)
def attraction (m : Data) := m.G*(m.m₁^2/2+2*m.m₁*m.m₃)
def span (m : Data) (h : ℝ) := attraction m/(|h|+1-h)
def rate (m : Data) (h t : ℝ) := Real.sqrt ((|h|+1)/(denom m*(1+t^2)))

def start (m : Data) (h : ℝ) : Triple :=
  ⟨![-span m h,0,0],![span m h,0,0],0⟩

def speed (m : Data) (h t : ℝ) : Triple :=
  let d:=rate m h t
  let U:V ℝ:=![0,-m.m₃*d,-m.m₃*d*t]
  ⟨U,U,![0,2*m.m₁*d,2*m.m₁*d*t]⟩

def launch (m : Data) (h t : ℝ) : Snapshot := (start m h,speed m h t)

lemma high (m : Data) : 0<denom m ∧ 0<attraction m := by
  have := m.h₁
  have := m.h₃
  have := m.hG
  unfold denom attraction
  constructor <;> positivity

lemma deep (m : Data) (h : ℝ) : 0<span m h := by
  exact div_pos (high m).2 (by linarith [le_abs_self h])

lemma moving (m : Data) (h t : ℝ) : 0<rate m h t := by
  have := (high m).1
  unfold rate
  positivity

lemma square (m : Data) (h t : ℝ) :
    denom m*(1+t^2)*(rate m h t)^2=|h|+1 := by
  have a:= (high m).1
  unfold rate
  rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]

lemma valid (a : m.m₁=m.m₂) (h t : ℝ) : m.Valid (launch m h t) := by
  constructor
  · have d:=deep m h
    refine ⟨?_,?_,?_⟩ <;> intro e <;> have b := congrFun e 0 <;>
      norm_num [launch,start] at b <;> linarith
  constructor <;> unfold Centered <;> funext i <;> fin_cases i <;>
    norm_num [launch,start,speed,←a] <;> ring

lemma spin (a : m.m₁=m.m₂) (h t : ℝ) :
    m.angular (start m h) (speed m h t)=0 := by
  funext j
  fin_cases j <;> norm_num [angular,start,speed,cross,←a]

end
end Three.IsoPencil
