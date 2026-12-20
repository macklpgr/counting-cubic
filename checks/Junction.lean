/- Padded routing. This is the finite connectivity argument after removing
   internal path vertices. We certify connectivity by constancy of every
   Boolean colouring. No graph-to-path reduction is assumed to have
   been verified here. Lean 4.24.0, standard library. -/
namespace Padded

-- After all paths in P are reduced, the possibilities up to naming the two
-- output positions. p is the sole input, j is the colour on the jump.
def first (cap : Bool) (p j a b : Bool) : Prop :=
  if cap then p = j ∧ a = b else p = a ∧ j = b

-- At Q, q₀ is distinguished. In the cap case q₁ and q₂ connect, with d
-- going to q₀. In the other case the jump goes to q₀.
def last (cap : Bool) (j c d q₀ q₁ q₂ : Bool) : Prop :=
  if cap then j = c ∧ d = q₀ ∧ q₁ = q₂
  else j = q₀ ∧ c = q₁ ∧ d = q₂

-- Name through positions by their preimages at Q. Two root cuts allow
-- two different through positions; alternatively choose the 3-path strip.
inductive Through | zero | one | two deriving DecidableEq
open Through

def root (r : Through) (p q₀ q₁ q₂ : Bool) : Prop :=
  match r with
  | zero => p = q₀ ∧ q₁ = q₂
  | one => p = q₁ ∧ q₀ = q₂
  | two => p = q₂ ∧ q₀ = q₁

def middle (flip : Bool) (a b c d : Bool) : Prop :=
  if flip then a = d ∧ b = c else a = c ∧ b = d

def connects (u v : Bool) (r : Through) (flip : Bool) : Prop :=
  ∀ p j a b c d q₀ q₁ q₂ : Bool,
    first u p j a b → last v j c d q₀ q₁ q₂ → root r p q₀ q₁ q₂ →
    middle flip a b c d →
    j = p ∧ a = p ∧ b = p ∧ c = p ∧ d = p ∧ q₀ = p ∧ q₁ = p ∧ q₂ = p

theorem route (u v : Bool) (r : Through) (avoid : r ≠ zero) :
    connects u v r (decide (r = one) && !v) := by
  intro p j a b c d q₀ q₁ q₂ h₁ h₂ h₃ h₄
  cases r <;> cases u <;> cases v <;>
    simp [first,last,root,middle] at h₁ h₂ h₃ h₄ avoid <;> grind

theorem two_options (u v : Bool) (x y : Through) (h : x ≠ y) :
    ∃ r, (r = x ∨ r = y) ∧ ∃ flip, connects u v r flip := by
  by_cases e : x = zero
  · exact ⟨y, .inr rfl, _, route u v y (by grind)⟩
  · exact ⟨x, .inl rfl, _, route u v x e⟩
#print axioms route
#print axioms two_options
end Padded
