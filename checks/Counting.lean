import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Independent checks for the counting proof. The changed-edge lemma is for
arbitrary binary relations on an arbitrary vertex type, using walks of bounded
length. Paths need not be shortest. The counting recurrence starts from the
switch multiplicity inequality; the switching itself is not formalized here. -/
namespace CubicCount

variable {V : Type*}

inductive Within (E : V → V → Prop) (x : V) : ℕ → V → Prop where
  | nil (n : ℕ) : Within E x n x
  | step {n : ℕ} {a b : V} :
      Within E x n a → E a b → Within E x (n+1) b

/-- A release z is an old neighbour of t. Moving from z through the new
    edge t-u costs at least two steps. Traversing it backwards is redundant. -/
theorem radius {E F : V → V → Prop} {z u t : V}
    (hzt : E z t) (hz₁ : z ≠ t) (hz₂ : z ≠ u)
    (ed : ∀ a b, F a b → E a b ∨ (a = t ∧ b = u) ∨ (a = u ∧ b = t))
    {r : ℕ} {s : V} (p : Within F z r s) :
    Within E z r s ∨ (2 ≤ r ∧ Within E u (r-2) s) := by
  induction p with
  | nil n => exact Or.inl (.nil n)
  | @step n a b path hab ih =>
    rcases ed a b hab with old | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih with q | ⟨h, q⟩
      · exact .inl (.step q old)
      · right
        refine ⟨by omega, ?_⟩
        rw [show n+1-2 = n-2+1 by omega]
        exact .step q old
    · have pos : n ≠ 0 := by
        intro e
        subst n
        cases path
        exact hz₁ rfl
      exact .inr ⟨by omega, .nil _⟩
    · exact .inl (.step (.nil _) hzt)

/-- The sharper proof tests each target in a different graph. -/
theorem targets [DecidableEq V] {E F : V → V → V → Prop}
    {z u t : V} {S T : Finset V} (sub : T ⊆ S)
    (hzt : ∀ s, E s z t) (hz₁ : z ≠ t) (hz₂ : z ≠ u)
    (ed : ∀ s a b, F s a b → E s a b ∨ (a = t ∧ b = u) ∨ (a = u ∧ b = t))
    (r : ℕ) :
    letI := Classical.propDecidable
    (T.filter fun s => Within (F s) z (r+2) s).card ≤
      (T.filter fun s => Within (E s) z (r+2) s).card +
      (S.filter fun s => Within (E s) u r s).card := by
  classical
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro s h
  rcases Finset.mem_filter.mp h with ⟨hs, hp⟩
  rcases radius (hzt s) hz₁ hz₂ (ed s) hp with h1 | ⟨_, h2⟩
  · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hs, h1⟩))
  · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨sub hs, by simpa using h2⟩))

open Nat

/-- Factorial lower bound after clearing denominators:
    q^q A_q ≥ q! c^q, where c is the number of usable candidate blocks. -/
theorem completions (A : ℕ → ℕ) (c q : ℕ)
    (start : A 0 = 1)
    (sw : ∀ i, i < q → (q-i) * c * A i ≤ q * A (i+1)) :
    q.factorial * c^q ≤ q^q * A q := by
  have aux (i : ℕ) (hi : i ≤ q) :
      q.factorial * c^i ≤ q^i * A i * (q-i).factorial := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have prev := ih (by omega)
      have h := Nat.mul_le_mul_left (q^i) (sw i (by omega))
      have eq : (q-i).factorial = (q-i) * (q-(i+1)).factorial := by
        conv => lhs; rw [show q-i = q-(i+1)+1 by omega, factorial_succ]
        rw [show q-(i+1)+1 = q-i by omega]
      rw [eq] at prev
      rw [pow_succ, pow_succ]
      calc
        _ = q.factorial * c^i * c := by ring
        _ ≤ q^i * A i * ((q-i) * (q-(i+1)).factorial) * c :=
          Nat.mul_le_mul_right c prev
        _ = q^i * ((q-i)*c*A i) * (q-(i+1)).factorial := by ring
        _ ≤ q^i * (q*A (i+1)) * (q-(i+1)).factorial :=
          Nat.mul_le_mul_right _ h
        _ = _ := by ring
  simpa using aux q le_rfl

/-- Uniform geometric error bound in the sharpened rotation argument,
    scaled to fractions of the target set without any asymptotic notation. -/
theorem escape (X : ℕ → ℚ) (k : ℕ) (start : X 0 ≤ 1/100)
    (step : ∀ i, i < k → X (i+1) ≤ X i + 2/3 * (1/4 : ℚ)^(k-(i+1))) :
    X k ≤ 809/900 := by
  have aux (i : ℕ) (hi : i ≤ k) :
      X i ≤ 1/100 + 8/9 * (1/4 : ℚ)^(k-i) := by
    induction i with
    | zero =>
      have h : (0:ℚ) ≤ (1/4 : ℚ)^(k-0) := by positivity
      linarith
    | succ i ih =>
      have prev := ih (by omega)
      rw [show k-i = k-(i+1)+1 by omega, pow_succ] at prev
      linarith [step i (by omega)]
  have last := aux k le_rfl
  rw [Nat.sub_self, pow_zero] at last
  linarith

/-- Last step of (4). At a penultimate vertex reached via a matching edge,
    u has two cycle neighbours x,y. In the current path order pred u is one of
    them. An extension cannot use pivot u because its incoming matching
    edge was deleted for that test. The remaining pivots inject into one slot.
    The abstraction assumes the predecessor property on intact path arcs. -/
theorem finalStep {V : Type*} [DecidableEq V] {T : Finset V} {u x y : V}
    (pred : V → V)
    (ordered : pred u = x ∨ pred u = y)
    (via : ∀ t ∈ T, pred t = x ∨ pred t = y)
    (unique : ∀ a ∈ insert u T, ∀ b ∈ insert u T, pred a = pred b → a = b)
    (del : u ∉ T) : T.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have branch (v : V) (hv : v ∈ T) : pred v ≠ pred u := by
    intro e
    have eq := unique v (Finset.mem_insert_of_mem hv) u (Finset.mem_insert_self ..) e
    exact del (eq ▸ hv)
  apply unique a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
  have ea := branch a ha
  have eb := branch b hb
  have va := via a ha
  have vb := via b hb
  grind

#print axioms finalStep
#print axioms radius
#print axioms targets
#print axioms completions
#print axioms escape
end CubicCount
