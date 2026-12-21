module

public import LinePath.Elision

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
open Tilt Beam Horizon
variable {m : Vec ℝ} {q v : ℝ→Row Label ℝ} {u : Row Label ℝ} {I : Set ℝ}
  {x y G : ℝ}

/-- Only one orientation of each ordering is needed. -/
lemma orient_sites {f : Vec ℝ} {w : V ℝ} (s : StrictMono f)
    (e : ∀ i, u i-u 0=(f i-f 0) • w) :
    ∃ x y, 2<x ∧ x<y ∧ InOrder u x y := by
  let a i:=f i-f 0
  have ha : StrictMono a:=fun _ _ h=>sub_lt_sub_right (s h) _
  have o : 0<a 1:=sub_pos.mpr (s (by decide))
  let g i:=2*a i/a 1
  have k : StrictMono g:=fun _ _ h=>div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (ha h) (by norm_num)) o
  have y : g 1=2:=by dsimp [g];field_simp
  have b : sites (g 2) (g 3)=g := by
    funext i
    fin_cases i
    · change 0=g 0
      simp [g,a]
    · exact y.symm
    · rfl
    · rfl
  refine ⟨g 2,g 3,y ▸ k (show (1:Label)<2 by decide),k (by decide),?_⟩
  intro i
  rw [b,e,e,←mul_smul]
  congr 1
  change a i=g i/2*a 1
  unfold g
  field_simp

lemma twelve_orders (d : Apart u) (h : Straight u) :
    ∃ π∈LineCensus.orders, ∃ x y, 2<x ∧ x<y ∧ InOrder (u ∘ π) x y := by
  obtain ⟨w,_,_,e,_⟩:=h.choose
  obtain ⟨π,b,s⟩:=LineCensus.forward_sort (e.inject d)
  refine ⟨π,b,?_⟩
  rcases s with s|s
  · exact orient_sites (w:=w) s (fun i=>e (π i) (π 0))
  apply orient_sites (w:=-w) s
  intro i
  simp only [Function.comp_apply,e (π i) (π 0),neg_sub_neg,sub_smul,smul_neg]
  abel

def Checked (m : Vec ℝ) :=
  ∀ x y l, 2<x → x<y → Balanced (mass m) x y l → Pass (mass m) x y l

lemma Checked.scale (e : Checked m) (g : G≠0) : Checked (fun i=>G*m i) := by
  have h : mass (fun i=>G*m i) = mass m := by
    funext i
    unfold mass LineGuard.factor
    change G*m i/(G*m 0/195)=m i/(m 0/195)
    rw [mul_div_assoc G (m 0) 195,mul_div_mul_left _ _ g]
  simpa only [Checked,h] using e

theorem Checked.exclusion (e : Checked m) (s : Separate m I q v u) (r : InOrder u x y)
    (h : 2<x) (k : x<y) (flat : ∀ᶠ t in atTop,leanOn (q t))
    (c : ¬Independent m u) : Plane I q := by
  by_contra np
  obtain ⟨_,_,hc⟩:=r.central h k s c
  obtain ⟨_,_,_,_,_,_,_,b,f⟩:=oriented hc r flat np
  exact (e _ _ _ h k b).excludes h k b f

/-- The remaining hypothesis is a finite collection of tests at the ordered
central configurations. The scope includes arbitrary gravity, even for
lists with some equal entries. -/
theorem fixed (h : ¬LineCensus.Paired m)
    (tests : ∀ π ∈ LineCensus.orders, Checked (m ∘ π)) : LineOpen.Restriction m := by
  intro G I q v u g p op conn a dq dv late distinct limit flat line
  have s : Separate (fun i=>G*m i) I q v u :=
    ⟨Four.newton g p op conn a dq dv,late,distinct,limit⟩
  by_contra np
  have e : ¬Independent (fun i=>G*m i) u := fun r=>
    h ((LineCensus.characterized g p).mp ⟨I,q,v,u,s,line,r,flat,np⟩)
  obtain ⟨π,b,x,y,d,k,r⟩:=twelve_orders distinct line
  have fq : ∀ᶠ t in atTop,leanOn (q t ∘ π) := by
    filter_upwards [flat] with t ht
    obtain ⟨n,j,l⟩:=ht
    exact ⟨n,j,fun i z=>l (π i) (π z)⟩
  have u₀ : ¬Independent ((fun i=>G*m i) ∘ π) (u ∘ π) := by
    intro hh
    apply e
    simpa [Function.comp_def] using LineCensus.permute π.symm hh
  obtain ⟨n,t,c⟩:=((tests π b).scale g.ne').exclusion (Oar.transfer π s) r d k fq u₀
  apply np
  refine ⟨n,t,?_⟩
  intro a ha i j
  simpa using c a ha (π.symm i) (π.symm j)

end LinePath
