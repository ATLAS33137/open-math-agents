import Lean

namespace A123365SharedK

def localCount (q : Int) := q^2 - q + 1
def firstError (p q r k : Int) := (p+2)*localCount q - k*r^2 - 2*(r+1)
def secondError (p q r k : Int) := k*(r-1) - (q-1)*(2*q-p)
def squareError (p q r : Int) := (p+2)*localCount q*localCount r - p*q^2*r^2 - 2

theorem recombine (p q r k : Int) :
    (r-1)*firstError p q r k + r^2*secondError p q r k = -squareError p q r := by
  unfold firstError secondError squareError localCount
  grind

theorem eliminate (p q r k : Int) :
    (q-1)*firstError p q r k - localCount q*secondError p q r k =
    2*(q-1)*(q^3-r) - k*((r-1)*localCount q+(q-1)*r^2) := by
  unfold firstError secondError localCount
  grind

theorem shared_implies_square {p q r k : Int}
    (h : firstError p q r k = 0) (g : secondError p q r k = 0) :
    squareError p q r = 0 := by
  have e := recombine p q r k
  rw [h,g] at e
  omega

#print axioms shared_implies_square
end A123365SharedK
