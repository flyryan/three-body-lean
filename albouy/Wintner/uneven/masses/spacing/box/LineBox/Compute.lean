module

public import LineBox.Divide
public import LineSeries.Travel

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical

def gridBox (x y : Ball) : Vec Ball := ![0,count 2,x,y]
def rayBox (s t : Ball) : Vec Ball := ![0,0,s,t]

def square (x : Ball) := x*x
def cube (x : Ball) := x*x*x

def directed (X : Vec Ball) (i j : Label) := if i<j then X j-X i else X i-X j

def edges (X : Vec Ball) (i j : Label) :=
  if i=j then 0 else cube (1 / directed X i j)

def program (μ X : Vec Ball) (l b t r a u z : Ball) : Seed Ball where
  X:=X
  U:=fun i=>b*rayBox 1 t i
  V:=fun i=>u*X i+(r*X i+rayBox 1 t i)
  μ:=μ
  cube:=edges X
  sq i j:=if i=j then 0 else 1 / square (X j-X i)
  a:=a
  w:=z
  gain n:=1/count ((n+1)*n)
  drift n:=l*(1-count ((n-1)*n)/count 2)
  slope n k:=(0-count (3*(k+1)+2*(n-k)))/count (2*(n+1))

def evalRows (μ X : Vec Ball) (l b t r : Ball) : Table Ball := fun n k a u z=>
  output (program μ X l b t r a u z) n / (if k=1 then a else square a)

end LineBox
