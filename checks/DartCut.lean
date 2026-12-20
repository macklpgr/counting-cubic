import EvenPowers
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/- Directed-edge form of inequality (6). Vertices have three outgoing
   darts each, paired with the reverse dart by a colour-flipping involution.
   Parallel edges in the provisional reserve completion are allowed. -/
namespace DartCut
open scoped RealInnerProductSpace
open Finset
noncomputable section
abbrev Dart (V : Type*) := V × Fin 3
abbrev Vec (V : Type*) := EuclideanSpace ℝ (Dart V)
variable {V : Type*} [Fintype V]

structure Graph (V : Type*) where
  rev : Dart V → Dart V
  inv : Function.Involutive rev
  col : V → Bool
  swap : ∀ a, col (rev a).1 = !(col a.1)

namespace Graph
variable (G : Graph V)
def R : Vec V →ₗ[ℝ] Vec V where
  toFun x := WithLp.toLp 2 (fun d => x (G.rev d))
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

def mean (x : Vec V) (v : V) := (x (v,0)+x (v,1)+x (v,2))/3

def Q : Vec V →ₗ[ℝ] Vec V where
  toFun x := WithLp.toLp 2 (fun d => x d - mean x d.1)
  map_add' x y := by
    apply PiLp.ext
    intro d
    change (x d + y d) - mean (x+y) d.1 = (x d - mean x d.1) + (y d - mean y d.1)
    simp only [mean,PiLp.add_apply]
    ring
  map_smul' a x := by
    apply PiLp.ext
    intro d
    change a * x d - mean (a • x) d.1 = a * (x d - mean x d.1)
    simp only [mean,PiLp.smul_apply,smul_eq_mul]
    ring

lemma q_apply (x : Vec V) (d : Dart V) : Q x d = x d - mean x d.1 := rfl
lemma r_apply (x : Vec V) (d : Dart V) : G.R x d = x (G.rev d) := rfl

lemma inner_sum (x y : Vec V) : ⟪x,y⟫ = ∑ d, x d * y d := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro d _
  simp [RCLike.inner_apply, mul_comm]

def model : EvenPowers.Model (Vec V) where
  R := G.R
  Q := Q
  reverse x := by
    apply PiLp.ext
    intro d
    exact congrArg (fun a => x a) (G.inv d)
  iso x y := by
    simp only [inner_sum,r_apply]
    exact Equiv.sum_comp (G.inv.toPerm G.rev) (fun d => x d * y d)
  proj x y := by
    rw [inner_sum,inner_sum,Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro v _
    simp only [Fin.sum_univ_three, q_apply, mean]
    ring

-- The two permitted moves delete the reverse slot and keep both other
-- occurrences, including distinct parallel edges.
def nbr (a : Dart V) (i : Fin 3) : Dart V := ((G.rev a).1, (G.rev a).2+i)
lemma step (x : Vec V) (a : Dart V) :
    G.model.P x a = (x (G.nbr a 1) + x (G.nbr a 2))/2 := by
  change (x - (3/2 : ℝ) • Q x) (G.rev a) = _
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, q_apply, mean,nbr]
  generalize G.rev a = d
  obtain ⟨v,i⟩ := d
  let y := fun j : Fin 3 => x (v,j)
  change y i - 3 / 2 * (y i - (y 0 + y 1 + y 2)/3) = (y (i+1)+y (i+2))/2
  have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases3 with rfl|rfl|rfl
  · change y 0 - 3 / 2 * (y 0 - _) = (y 1 + y 2)/2
    ring
  · change y 1 - 3 / 2 * (y 1 - _) = (y 2 + y 0)/2
    ring
  · change y 2 - 3 / 2 * (y 2 - _) = (y 0 + y 1)/2
    ring

variable [DecidableEq V]

def ind (S : Finset (Dart V)) : Vec V :=
  WithLp.toLp 2 (fun a => if a ∈ S then 1 else 0)

def side (b : Bool) := univ.filter fun a : Dart V => G.col a.1 = b

def count (S : Finset (Dart V)) : ℕ → Dart V → ℕ
  | 0, a => if a ∈ S then 1 else 0
  | k+1, a => count S k (G.nbr a 1) + count S k (G.nbr a 2)

lemma prob (S : Finset (Dart V)) (k : ℕ) (a : Dart V) :
    (G.count S k a : ℝ) = (2:ℝ)^k * G.model.A k (ind S) a := by
  induction k generalizing a with
  | zero =>
    change ((if a ∈ S then 1 else 0 : ℕ) : ℝ) = (2:ℝ)^0 * (if a ∈ S then 1 else 0)
    simp
  | succ k ih =>
    rw [count, Nat.cast_add,ih,ih,EvenPowers.Model.step,step,pow_succ]
    ring

lemma side_step (b : Bool) :
    G.model.P (ind (G.side b)) = ind (G.side (!b)) := by
  apply PiLp.ext
  intro a
  rw [step]
  have atSide (c : Bool) (d : Dart V) : ind (G.side c) d = if G.col d.1=c then 1 else 0 := by
    change (if d ∈ G.side c then (1:ℝ) else 0) = _
    simp [side]
  simp only [atSide,nbr,G.swap]
  cases G.col a.1 <;> cases b <;> norm_num

lemma stationary (b : Bool) (k : ℕ) :
    G.model.A (2*k) (ind (G.side b)) = ind (G.side b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,show 2*k+2=2*k+1+1 by omega,
      EvenPowers.Model.step,EvenPowers.Model.step,ih,side_step,side_step,Bool.not_not]

lemma sideC (b : Bool) : G.model.C (ind (G.side b)) = ind (G.side b) := by
  apply PiLp.ext
  rintro ⟨v,j⟩
  have same (i : Fin 3) : ind (G.side b) (v,i) = ind (G.side b) (v,j) := by
    change (if (v,i) ∈ G.side b then (1:ℝ) else 0) =
      if (v,j) ∈ G.side b then 1 else 0
    simp [side]
  change (ind (G.side b) - (3/2 : ℝ) • Q (ind (G.side b))) (v,j) = _
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, q_apply, mean,
    same 0,same 1,same 2]
  ring

lemma sum_ind (S : Finset (Dart V)) (x : Vec V) :
    ⟪ind S, x⟫ = ∑ a ∈ S, x a := by
  rw [inner_sum]
  have eq (a : Dart V) : ind S a * x a = if a ∈ S then x a else 0 := by
    change (if a ∈ S then (1:ℝ) else 0) * x a = _
    split <;> simp
  simp only [eq,sum_ite_mem,univ_inter]

lemma mass {S U : Finset (Dart V)} (h : S ⊆ U) :
    ⟪ind S, ind U⟫ = (S.card:ℝ) := by
  rw [sum_ind]
  calc
    _ = ∑ _ ∈ S, (1:ℝ) := by
      apply sum_congr rfl
      intro a ha
      exact if_pos (h ha)
    _ = _ := by simp

omit [DecidableEq V] in
lemma spread (k : ℕ) (x y : Vec V) (r : ℝ) :
    G.model.A k (x - r • y) = G.model.A k x - r • G.model.A k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [EvenPowers.Model.step,ih,EvenPowers.Model.step,EvenPowers.Model.step]
    simp only [EvenPowers.Model.P,EvenPowers.Model.C,map_sub,map_smul]
    module

-- inequality (6), with no external spectral input or connectivity assumption.
theorem retained (b : Bool) (k : ℕ) (X : Finset (Dart V)) (hx : X ⊆ G.side b)
    (hpos : 0 < (G.side b).card) :
    (X.card:ℝ)^2 / (G.side b).card - 42*X.card/((k:ℝ)+1) ≤
      ⟪ind X, G.model.A (2*k) (ind X)⟫ := by
  let u := ind (G.side b)
  let x := ind X
  let q : ℝ := X.card / ((G.side b).card:ℝ)
  have uu : ⟪u,u⟫ = ((G.side b).card:ℝ) := mass (Subset.refl _)
  have xu : ⟪x,u⟫ = (X.card:ℝ) := mass hx
  have ux : ⟪u,x⟫ = (X.card:ℝ) := (real_inner_comm _ _).trans xu
  have xx : ⟪x,x⟫ = (X.card:ℝ) := mass (Subset.refl _)
  have fix : G.model.A (2*k) u = u := G.stationary b k
  have left : ⟪u,G.model.A (2*k) x⟫ = (X.card:ℝ) := by
    have a := G.model.transferC (2*k) u x
    rw [fix, show G.model.C u = u from G.sideC b] at a
    exact a.symm.trans ux
  have hp : 0 < ((G.side b).card:ℝ) := by exact_mod_cast hpos
  have prod : q * ((G.side b).card:ℝ) = X.card := div_mul_cancel₀ _ hp.ne'
  have lower := G.model.even_bound k (x - q • u)
  rw [← real_inner_self_eq_norm_sq, spread, fix] at lower
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    uu,xu,ux,xx,left,prod] at lower
  have target : q * X.card = (X.card:ℝ)^2 / (G.side b).card := by
    unfold q
    rw [div_mul_eq_mul_div, sq]
  rw [← target, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  change (q * X.card - ⟪x, G.model.A (2*k) x⟫) * _ ≤ _
  have hq : 0 ≤ q * X.card := by unfold q; positivity
  linarith only [hq,lower]

lemma counts_sum (k : ℕ) (X Y : Finset (Dart V)) :
    ((∑ a ∈ X, G.count Y k a : ℕ):ℝ) =
      2^k * ⟪ind X, G.model.A k (ind Y)⟫ := by
  rw [sum_ind,Nat.cast_sum, mul_sum]
  exact sum_congr rfl (fun a _ => G.prob Y k a)

lemma split_ind {X Y : Finset (Dart V)} (h : X ⊆ Y) :
    ind (Y \ X) = ind Y - (1:ℝ) • ind X := by
  rw [one_smul]
  apply PiLp.ext
  intro a
  rw [PiLp.sub_apply]
  change (if a ∈ Y \ X then (1:ℝ) else 0) =
    (if a ∈ Y then 1 else 0) - (if a ∈ X then 1 else 0)
  by_cases ha : a ∈ X
  · simp [ha,h ha]
  · simp [ha]

-- The cut estimate for a set of good destinations with a one-row upper
-- bound. count is the number of walks, not an assumed matrix entry.
theorem crossing (b : Bool) (k : ℕ) (X U : Finset (Dart V))
    (incl : X ⊆ U) (good : U ⊆ G.side b) (pos : 0 < (G.side b).card)
    (ρ : ℝ) (rows : ∀ a ∈ X, (G.count U (2*k) a : ℝ) ≤ 2^(2*k) * ρ) :
    ((∑ a ∈ X, G.count (U \ X) (2*k) a : ℕ):ℝ) ≤
      2^(2*k) * (X.card:ℝ) * (ρ - X.card / ((G.side b).card:ℝ) + 42/((k:ℝ)+1)) := by
  have hsum : ((∑ a ∈ X, G.count U (2*k) a : ℕ):ℝ) ≤
      (X.card:ℝ) * (2^(2*k) * ρ) := by
    rw [Nat.cast_sum]
    simpa using sum_le_sum rows
  rw [counts_sum] at hsum
  rw [counts_sum, split_ind incl, spread, one_smul, inner_sub_right]
  have l := G.retained b k X (incl.trans good) pos
  have ml := mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ 2^(2*k) by positivity)
  simp only [div_eq_mul_inv] at ml ⊢
  linarith only [ml,hsum]

#print axioms retained
#print axioms crossing
end Graph
end
end DartCut
