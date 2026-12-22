import JetRank

/-! Masses (1,2,3), G = 1. Coordinates X,Y,U,V,R where X,Y are
consecutive gaps, U,V their rates and R = 60 / physical distance.
The lifted vector field differentiates in time scaled by 60³. -/
namespace Three.OneJet
open Expr

def X : V Expr := ![var 0,var 1,var 2]
def Y : V Expr := ![var 3,var 4,var 5]
def U : V Expr := ![var 6,var 7,var 8]
def W : V Expr := ![var 9,var 10,var 11]
def Z : V Expr := fun i => X i + Y i
def T : V Expr := fun i => U i + W i
def A := var 12
def B := var 13
def C := var 14

def cube (r : Expr) := r*r*r
def dot (q v : V Expr) := q 0*v 0 + q 1*v 1 + q 2*v 2
def torque (q v : V Expr) (i j : Fin 3) :=
  q i * v j + scale (-1) (q j * v i)
def spin (i j : Fin 3) := scale 2 (torque X U i j) + scale 6 (torque Y W i j) +
  scale 3 (torque Z T i j)
def energy := scale 30 (scale 2 (dot U U) + scale 6 (dot W W) + scale 3 (dot T T)) +
  scale (-6) (scale 2 A + scale 6 B + scale 3 C)

def left (i : Fin 3) := scale (-3) (cube A * X i) + scale 3 (cube B * Y i) +
  scale (-3) (cube C * Z i)
def right (i : Fin 3) := cube A * X i + scale (-5) (cube B * Y i) +
  scale (-1) (cube C * Z i)
def radial (r : Expr) (q v : V Expr) := scale (-60) (cube r * dot q v)
def flow : Row Expr :=
  ![scale 216000 (U 0),scale 216000 (U 1),scale 216000 (U 2),
    scale 216000 (W 0),scale 216000 (W 1),scale 216000 (W 2),
    left 0,left 1,left 2,right 0,right 1,right 2,radial A X U,radial B Y W,radial C Z T]

def reading := scale (-5) (X 2) + scale (-3) (Y 2)
def jet (n : ℕ) := series (stages flow n) reading n
def outputs : Row Expr :=
  ![A*A*dot X X,B*B*dot Y Y,C*C*dot Z Z,energy,spin 1 2,spin 2 0,spin 0 1,
    jet 0,jet 1,jet 2,jet 3,jet 4,jet 5,jet 6,jet 7]
def seed : Row ℤ := ![3,0,0,-3,4,0,30,0,0,-30,40,30,20,12,15]

end Three.OneJet
