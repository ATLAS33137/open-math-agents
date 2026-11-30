import A395008UniformTraces
import Mathlib.NumberTheory.SumFourSquares

namespace A395008IndividualTrace
open A395008UniformTraces A395008HurwitzShell A395008CubicProjection

def q : Q := ⟨32, 3, 0, 0, 0⟩

theorem primeWitness : Nat.Prime 1033 := by decide +kernel

theorem shellWitness : q ∈ quaternions 1033 := membership.mpr ⟨Or.inl rfl, rfl⟩

theorem fourthViolation :
    4*1033*(3*1033^4)^2 < (1033+1)^2*(rowTrace fourth q).natAbs^2 := by decide +kernel

theorem sixthViolation :
    4*1033*(30*1033^6)^2 < (1033+1)^2*(rowTrace sixth q).natAbs^2 := by decide +kernel

#print axioms primeWitness
#print axioms shellWitness
#print axioms fourthViolation
#print axioms sixthViolation
end A395008IndividualTrace
