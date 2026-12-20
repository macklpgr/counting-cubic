/- Five-state calculation. Entries of x are column values on
   AA, AI, IA, local II and jump II respectively. -/
namespace Suffix
structure Row where
  aa : Nat
  ai : Nat
  ia : Nat
  u : Nat
  v : Nat

def Row.step (x : Row) : Row :=
  ⟨x.aa+x.ai, x.u+x.v, x.aa+x.aa, x.ia+x.v, x.ia+x.u⟩

def Row.mass (x : Row) : Nat := 2*x.aa+x.ai+x.ia+x.u+x.v
def Row.lower (x : Row) : Nat := 8*x.aa+2*x.ai+2*x.ia+4*x.u+4*x.v

theorem stationary (x : Row) : x.step.mass = 2*x.mass := by
  simp only [Row.step, Row.mass]
  omega

theorem common (x : Row) :
    let y := x.step.step.step.step.step
    x.lower ≤ y.aa ∧ x.lower ≤ y.ai ∧ x.lower ≤ y.ia ∧
    x.lower ≤ y.u ∧ x.lower ≤ y.v := by
  simp only [Row.step, Row.lower]
  omega

#print axioms stationary
#print axioms common
end Suffix
