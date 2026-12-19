module

public import Chords.Square
public import Chords.Balance

/-! The complete coordinate lists. In a crown the three radii from the center have the form U,V,U+V. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

variable {o : ι}

structure Crown (m x y : ι→F) (a b c d e f o : ι) : Prop where
  ax : x a=1
  ay : y a=0
  bx : x b=0
  by0 : y b=0
  cx : x c=0
  cy : y c=1
  dx : x d=2
  dy : y d=1
  ex : x e=1
  ey : y e=2
  fx : x f=2
  fy : y f=2
  ox : x o=1
  oy : y o=1
  mb : m b=m a
  mc : m c=m a
  md : m d=m a
  me : m e=m a
  mf : m f=m a
  mo : m o=7*m a/4
  labels : ∀ i,i=a ∨ i=b ∨ i=c ∨ i=d ∨ i=e ∨ i=f ∨ i=o

def Pattern (m x y : ι→F) (a b c : ι) :=
  (∃ d, Square m x y a b c d) ∨ (∃ d e f o,Crown m x y a b c d e f o)

def Unique (x y : ι→F) := ∀ ⦃i j⦄,x i=x j → y i=y j → i=j

structure Design (m x y : ι→F) (a b c : ι) : Prop where
  unique : Unique x y
  form : Pattern m x y a b c

def Model (q : Row ι F) (a b c : ι) (x y : ι→F) :=
  ∀ i,q i-q b=x i • (q a-q b)+y i • (q c-q b)

variable [Fintype ι] [Roots F]

theorem Hex.crown (p : Hex D q x y a b c d e f o) (S : SystemOn D q m) :
    Crown m x y a b c d e f o := by
  have g := p.fan.west.corner
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := p.mass S
  exact ⟨g.ax,g.ay,g.bx,g.by0,g.cx,g.cy,p.fan.west.dx,p.fan.west.dy,p.fan.east.dy,
    p.fan.east.dx,p.fx,p.fy,p.ox,p.oy,h₁,h₂,h₃,h₄,h₅,h₆,p.cover⟩

theorem stencil {X Y : V F} (S : SystemOn D q m) (g : Chart D q X Y x y) :
    ∃ a b c x y,Design m x y a b c ∧ Model q a b c x y := by
  obtain ⟨a,b,c,d,e,z,w,t,p,maxi⟩ := heaviest S g
  have k := p.west.corner
  refine ⟨a,b,c,z,w,⟨fun _ _ => k.ii S.run.apart,?_⟩,k.coords⟩
  rcases p.branch S maxi with h|⟨rfl,o,ox,oy⟩
  · exact .inl ⟨d,p.square S h⟩
  obtain ⟨f,h⟩ := p.hex S ox oy
  exact .inr ⟨d,e,f,o,h.crown S⟩

end Chords
