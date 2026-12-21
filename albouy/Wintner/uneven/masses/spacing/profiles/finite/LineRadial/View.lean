module

public import LineRadial.Powers

@[expose] public section
namespace LineRadial
noncomputable section
open LineScale PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]


structure Triple (A : Type) where
  x : A
  y : A
  z : A

def Triple.apply {A B : Type} (f : A→B) (u : Triple A) : Triple B :=
  ⟨f u.x, f u.y, f u.z⟩

structure Table (I A : Type) where
  t : I → A
  s : I → A
  ax : I → A
  ay : I → A
  az : I → A

variable {I : Type} [Fintype I] {A : Type} [CommRing A]

def takeWith (a b : I → A) := ∑ i, a i*b i

structure Data (p : Params K) (d : Table I K) : Prop where
  x0 : takeWith d.ax 1 = -1
  y0 : takeWith d.ay 1 = 0
  z0 : takeWith d.az 1 = 0
  xt : takeWith d.ax d.t = 0
  yt : takeWith d.ay d.t = 0
  zt : takeWith d.az d.t = 1
  xs : takeWith d.ax d.s = p.b
  ys : takeWith d.ay d.s = -p.n
  zs : takeWith d.az d.s = -p.k
  ytt : takeWith d.ay (d.t*d.t) = p.a
  ztt : takeWith d.az (d.t*d.t) = 0
  yts : takeWith d.ay (d.t*d.s) = p.p
  zts : takeWith d.az (d.t*d.s) = p.d
  yss : takeWith d.ay (d.s*d.s) = p.l
  zss : takeWith d.az (d.s*d.s) = p.e

def lane (d : Table I A) (u : Triple A⟦X⟧) (i : I) :=
  u.x + C (d.t i)*u.y + C (d.s i)*u.z

def scan (a : I → A) (b : I → A⟦X⟧) := ∑ i, C (a i)*b i

lemma scanned (a : I → A) (b : I → A⟦X⟧) (n : ℕ) :
    coeff n (scan a b)=takeWith a (fun i=>coeff n (b i)) := by
  simp only [scan,map_sum,coeff_C_mul,takeWith]

lemma scanning (a : I → A) (b : I → A⟦X⟧) (v : A⟦X⟧) :
    scan a (fun i=>b i*v)=scan a b*v := by
  simp only [scan,sum_mul,mul_assoc]

lemma scan_one (a : I → A) (b : A⟦X⟧) :
    scan a (fun _=>b)=C (takeWith a 1)*b := by
  simp only [scan,takeWith,map_sum,Pi.one_apply,mul_one,sum_mul]

lemma scan_add (a : I → A) (b c : I → A⟦X⟧) :
    scan a (fun i=>b i+c i)=scan a b+scan a c := by
  simp only [scan,mul_add,sum_add_distrib]

lemma scan_left (a : I → A) (b : A⟦X⟧) (c : I → A⟦X⟧) :
    scan a (fun i=>b*c i)=b*scan a c := by
  simp only [scan,mul_sum]
  apply sum_congr rfl
  intro i _
  ring1

lemma scan_elt (a b : I → A) : scan a (fun i=>C (b i))=C (takeWith a b) := by
  simp only [scan,takeWith,map_sum,map_mul]

lemma scan_lane (a : I → A) (d : Table I A) (u : Triple A⟦X⟧) :
    scan a (lane d u)=C (takeWith a 1)*u.x+C (takeWith a d.t)*u.y+
      C (takeWith a d.s)*u.z := by
  unfold lane
  simp only [scan_add,scanning,scan_one,scan_elt]

lemma scan_pair (a b c : I → A) :
    scan a (fun i=>C (b i)*C (c i)) = C (takeWith a (b*c)) := by
  simp only [scan,takeWith,Pi.mul_apply,map_sum,map_mul]

lemma scan_square (a : I → A) (d : Table I A) (u : Triple A⟦X⟧) :
    scan a (fun i=>lane d u i ^ 2)=C (takeWith a 1)*u.x^2+
      C (takeWith a d.t)*(2*u.x*u.y)+C (takeWith a d.s)*(2*u.x*u.z)+
      C (takeWith a (d.t*d.t))*u.y^2+C (takeWith a (d.t*d.s))*(2*u.y*u.z)+
      C (takeWith a (d.s*d.s))*u.z^2 := by
  have h : (fun i=>lane d u i ^ 2)=(fun i=>u.x^2+C (d.t i)*(2*u.x*u.y)+
      C (d.s i)*(2*u.x*u.z)+C (d.t i)*C (d.t i)*u.y^2+
      C (d.t i)*C (d.s i)*(2*u.y*u.z)+C (d.s i)*C (d.s i)*u.z^2) := by
    funext i
    rw [lane]
    ring1
  rw [h]
  simp only [scan_add,scanning,scan_one,scan_elt,scan_pair]

end

end LineRadial
