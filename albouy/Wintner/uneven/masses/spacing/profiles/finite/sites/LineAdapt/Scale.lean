module

public import LineAdapt.Launch
public import LineFibre.Shear

@[expose] public section
namespace LineAdapt
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineFold


open Four (Label)
open LineGuard

lemma vary {m : Label→ℝ} {u v l a δ t p g r : ℝ}
    (f : Family m u v l a 0 δ t p g) (z : r≠0) :
    Family (r • m) u v (r*l) (a/r) 0 δ t p g where
  scale:=div_ne_zero f.scale z
  sign:=f.sign
  depth:=f.depth
  cross:=f.cross
  data s hs:=by
    obtain ⟨J,P,L,N,e⟩:=f.data s hs
    have b : (fun i=>s*(a/r)*(r • m) i)=(fun i=>s*a*m i) := by
      funext i
      rw [Pi.smul_apply,smul_eq_mul]
      field_simp
    have c : s*(a/r)*(r*l)/2=s*a*l/2:=by field_simp
    exact ⟨J,P,L,N,by rw [b,c];exact e.first,by rw [b,c];exact e.second,
      by rw [b,c];exact e.third,e.start,e.law,e.flat⟩

namespace Site

def stretch (S : Site) (k : ℝ) : Site := {S with m:=k • S.m,l:=k*S.l}

def active (S : Site) := bend S.G.X (arm S.b S.t) (gravity S.m S.G.X)≠0

variable {S : Site} {a p g k w : ℝ}

lemma amplify (h : S.Center) (f : S.From a 1 p g) (e : S.active) (z : k≠0) :
    FitsAll (S.stretch k).raw := by
  have j : (S.stretch k).Center := by
    have b:=Balanced.grav h
    change gravity S.m S.G.X S.G.X=(-S.l) • S.G.X at b
    have q : gravity (k • S.m) S.G.X S.G.X=(-(k*S.l)) • S.G.X := by
      unfold gravity at b ⊢
      rw [LineFibre.vary_mass,b,smul_smul,mul_neg]
    exact fun i=>congrFun q i
  apply sufficient j (vary f z)
  intro v
  have c:=(S.stretch k).bend_read
  rw [v,mul_zero] at c
  change bend S.G.X (arm S.b S.t) (gravity (k • S.m) S.G.X)=0 at c
  unfold bend gravity at c
  rw [LineFibre.vary_mass,bracket_scale₃] at c
  exact (mul_ne_zero z e) c

theorem rays (h : S.Center) (f : S.From a 1 p g) (e : S.active) (l : S.l≠0)
    (v : S.m=fun i=>w*S.G.B i+S.l*S.G.C i) : ray S.G S.b S.t (w/S.l) := by
  intro r u
  have m : (r/S.l) • S.m=blend S.G (r*(w/S.l)) r := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,v,blend]
    field_simp
  have q:=amplify h f e (div_ne_zero u l)
  change FitsAll ((scene S.G S.b S.t ((r/S.l) • S.m)).start (r/S.l*S.l)) at q
  rw [m,div_mul_cancel₀ r l] at q
  exact q

end Site

end

end LineAdapt
