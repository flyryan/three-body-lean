module

public import LineSign.Window
public import LineSign.Values

@[expose] public section
namespace LineSign

namespace Pencil
open Scheme
set_option maxHeartbeats 1900000
set_option maxRecDepth 3400

namespace Gates

def outer : Window :=
  let x:=Form.left
  let y:=Form.right
  ⟨13+x,9+9*y,9,18⟩

def inner : Window :=
  let x:=Form.left
  let y:=Form.right
  ⟨3,9+x+3*y,2+x,13⟩

def slim : Window :=
  let x:=Form.left
  let y:=Form.right
  ⟨11*(2+y),(12+x)*(2+y)+55,(12+x)*(2+y),94⟩

def broad : Window :=
  let x:=Form.left
  let y:=Form.right
  ⟨3*(3+y),(2+x)*(3+y)+15,(2+x)*(3+y),27⟩

def corner : Window :=
  let x:=Form.left
  let y:=Form.right
  ⟨(9+3*x)*(5+2*y),(10+2*x)*(5+2*y)+(9+3*x)*(8+5*y),(10+2*x)*(5+2*y),240⟩

def trunk : Window :=
  let x:=Form.left
  let y:=Form.right
  ⟨(1+3*x)*(2+y),(6+2*x)*(2+y)+5*(1+3*x),(6+2*x)*(2+y),44⟩

def tip : Window :=
  let x:=Form.left
  let y:=Form.right
  ⟨2+y,(5+x)*(2+y)+5,(5+x)*(2+y),23⟩

def plain : Window :=
  let x:=Form.left
  let y:=Form.right
  ⟨x,y,1,1⟩

end Gates

end Pencil

end LineSign
