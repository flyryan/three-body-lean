module

public import Quay.Quiet

@[expose] public section
noncomputable section
namespace Quay
open Set Filter Topology Horizon Brine Jetty
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "fn" => (ℝ→ℝ)
variable {f g h k : fn} {A B C E F K H : ps} {x a b c : ℝ}
variable {X Y:Path} {i j o l f' g' i' j':fn}
variable {U V:Mat}
variable {Z:Path}
open Stern
variable {e₁ e₂:Edge} {M S J U₀ W:ℝ}
lemma fall (a:Read f A) (b:All g) (c:Read h 0) :
    Read (fun s=>f s+g s*h s) A := by
  obtain ⟨B,u⟩:=b.read
  simpa only [mul_zero,add_zero] using a.add (u.mul c)

lemma front_read (a:Read U.a A) (b:All U.b) (c:Read (tilt Z) 0) : Read (front U Z) A :=
  fall a b c

lemma rear_read (a:Read U.d A) (b:All U.b) (c:Read (tilt Z) 0) : Read (rear U Z) A := by
  obtain ⟨B,u⟩:=b.read
  have d:=a.sub (u.mul c)
  rw [mul_zero,sub_zero] at d
  exact d

lemma twist_read (a:Read U.c A) (b:All U.d) (c:All (front U Z)) (t:Read (tilt Z) 0) :
    Read (twist U Z) A := by
  obtain ⟨B,u⟩:=c.read
  have d:=(fall a b t).sub (u.mul t)
  rw [mul_zero,sub_zero] at d
  exact d

theorem Chart.signal (r:Chart X Y e₁ e₂ J U₀ W) (d:Joined X Y Z)
    (l:Term Z e₁ e₂ U₀) (i:Branch e₁.path (denom e₁.path) (invr e₁.path))
    (j:Branch e₂.path (denom e₂.path) (invr e₂.path)) :
    Signal e₁.path e₂.path e₁.weight e₁.a e₁.x e₂.weight e₂.a e₂.x U₀ := by
  obtain ⟨B,u,br⟩:=r.drift_a
  obtain ⟨C,v,cr⟩:=r.drift_d
  obtain ⟨F,y,w⟩:=r.rate_c
  obtain ⟨A,x,ar,a,e⟩:=l.radius
  obtain ⟨p,q,t⟩:=r.rate_basis
  obtain ⟨R,h⟩:=p.read
  have f:=front_read u r.drift_b l.tilt
  have k:=front_read h q l.tilt
  have i₀ : Station (drift X Y) (rate X Y) Z A B C _ F x J U₀ :=
    ⟨ar,br,cr,a,f,rear_read v r.drift_b l.tilt,e,twist_read r.drift_c v.all f.all l.tilt,
      r.drift_b,l.lower,k.all,l.spin,l.top,twist_read y t k.all l.tilt⟩
  obtain ⟨P,K,m⟩:=i₀.system (d.bent i₀.apart) d.toFrame.moves
  exact ⟨i,j,A,B,C,P,K,F,x,J,U₀,ar,br,cr,w,m⟩

theorem Chart.fan (r:Chart X Y e₁ e₂ J U₀ W) (d:Joined X Y Z)
    (l:Term Z e₁ e₂ U₀) (i:Branch e₁.path (denom e₁.path) (invr e₁.path))
    (j:Branch e₂.path (denom e₂.path) (invr e₂.path)) (m:0<M) (s:0<S)
    (g:Pull M S e₁ e₂) (h:Pull M S e₂ e₁) :
    Fan M S J U₀ W e₁ e₂ :=
  ⟨m,s,r.apart,r.first,r.second,g,h,r.signal d l i j⟩

end Quay
