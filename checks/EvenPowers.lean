import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A bound on even powers of the nonbacktracking transition. For the directed
   edges of a cubic graph, R reverses the edge and Q subtracts the mean at
   its tail. Only the operator identities below are used. -/
namespace EvenPowers
open scoped RealInnerProductSpace
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Model (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  R : E →ₗ[ℝ] E
  Q : E →ₗ[ℝ] E
  reverse : ∀ x, R (R x) = x
  iso : ∀ x y, ⟪R x, R y⟫ = ⟪x, y⟫
  proj : ∀ x y, ⟪Q x, y⟫ = ⟪Q x, Q y⟫

namespace Model
variable (M : Model E)
noncomputable def C (x : E) := x - (3/2 : ℝ) • M.Q x
noncomputable def P (x : E) := M.R (M.C x)
noncomputable def A (i : ℕ) (x : E) := M.P^[i] x

lemma qright (x y : E) : ⟪x, M.Q y⟫ = ⟪M.Q x, M.Q y⟫ := by
  rw [real_inner_comm, M.proj, real_inner_comm]
lemma rnorm (x : E) : ‖M.R x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, M.iso, real_inner_self_eq_norm_sq]
lemma loss (x : E) : ‖M.P x‖ ^ 2 = ‖x‖ ^ 2 - 3/4 * ‖M.Q x‖ ^ 2 := by
  rw [P, M.rnorm, C, norm_sub_sq_real, real_inner_smul_right, M.qright,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
  ring
lemma step (k : ℕ) (x : E) : M.A (k+1) x = M.P (M.A k x) :=
  Function.iterate_succ_apply' M.P k x
lemma shift (i k : ℕ) (x : E) : M.A (i+k) x = M.A i (M.A k x) :=
  Function.iterate_add_apply M.P i k x
lemma drop (i : ℕ) (x : E) : ‖M.A i x‖^2 - ‖M.A (i+1) x‖^2 =
    3/4 * ‖M.Q (M.A i x)‖^2 := by rw [M.step, M.loss]; ring

lemma energy (k : ℕ) (x : E) :
    (∑ i ∈ range k, ‖M.Q (M.A i x)‖^2) ≤ 4/3 * ‖x‖^2 := by
  have h := sum_range_sub' (fun i => ‖M.A i x‖^2) k
  simp only [M.drop, ← mul_sum, show M.A 0 x = x from rfl] at h
  linarith [sq_nonneg ‖M.A k x‖]
lemma contract (k : ℕ) (x : E) : ‖M.A k x‖^2 ≤ ‖x‖^2 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [M.step, M.loss]; linarith [sq_nonneg ‖M.Q (M.A k x)‖]

lemma symC (x y : E) : ⟪M.C x, y⟫ = ⟪x, M.C y⟫ := by
  rw [C, C, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, M.proj x y, M.qright x y]
lemma symR (x y : E) : ⟪M.R x, y⟫ = ⟪x, M.R y⟫ := by
  simpa only [M.reverse] using M.iso x (M.R y)
lemma transfer (i : ℕ) (x y : E) :
    ⟪M.R (M.A i x), y⟫ = ⟪M.R x, M.A i y⟫ := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih =>
    rw [M.step, P, M.reverse, M.symC, show M.A (i+1) y = M.A i (M.P y) from
      Function.iterate_succ_apply M.P i y, ← ih, P, M.iso]
lemma transferC (i : ℕ) (x y : E) :
    ⟪M.C (M.A i x), y⟫ = ⟪M.C x, M.A i y⟫ := by
  have h := M.transfer i (M.P x) y
  rw [← show M.A (i+1) x = M.A i (M.P x) from Function.iterate_succ_apply M.P i x,
      M.step, P, P, M.reverse, M.reverse] at h
  exact h

noncomputable def cost (x : E) := 3/4 * (5/2 * ‖M.Q x‖^2 + ‖M.Q (M.P x)‖^2)

lemma once (a z : E) :
    ⟪M.R z, a⟫ - ⟪M.R z, M.P (M.P a)⟫ ≤ M.cost a + M.cost z := by
  have eq : ⟪M.R z, a⟫ - ⟪M.R z, M.P (M.P a)⟫ =
      3/2 * (⟪M.Q (M.P z), M.Q a⟫ + 3/2 * ⟪M.R (M.Q z), M.Q a⟫ +
        ⟪M.Q z, M.Q (M.P a)⟫) := by
    have h : ⟪M.R z, M.Q a⟫ = ⟪M.Q (M.P z), M.Q a⟫ +
        3/2 * ⟪M.R (M.Q z), M.Q a⟫ := by
      rw [← M.qright (M.P z), P, C, map_sub, map_smul, inner_sub_left, real_inner_smul_left]
      ring
    rw [show M.P (M.P a) = M.R (M.C (M.P a)) from rfl, M.iso, C,
        inner_sub_right, real_inner_smul_right, M.qright z (M.P a)]
    rw [show ⟪z,M.P a⟫ = ⟪M.R z, a⟫ - 3/2 * ⟪M.R z,M.Q a⟫ by
      rw [P, ← M.symR z, C, inner_sub_right, real_inner_smul_right], h]
    ring
  have young (x y : E) : 2 * ⟪x,y⟫ ≤ ‖x‖^2 + ‖y‖^2 := by
    linarith [norm_sub_sq_real x y, sq_nonneg ‖x-y‖]
  rw [eq, cost, cost]
  linarith [young (M.Q (M.P z)) (M.Q a), young (M.R (M.Q z)) (M.Q a),
    M.rnorm (M.Q z), young (M.Q z) (M.Q (M.P a))]

lemma costs (k : ℕ) (x : E) :
    (∑ i ∈ range k, M.cost (M.A i x)) ≤ 7/2 * ‖x‖^2 := by
  have h i : M.cost (M.A i x) = 3/4 * (5/2 * ‖M.Q (M.A i x)‖^2 +
        ‖M.Q (M.A i (M.P x))‖^2) := by
    rw [cost, ← M.step, show M.A (i+1) x = M.A i (M.P x) from
      Function.iterate_succ_apply M.P i x]
  simp only [h, ← mul_sum, sum_add_distrib]
  linarith [M.energy k x, M.energy k (M.P x), M.loss x, sq_nonneg ‖M.Q x‖]

lemma paired (k : ℕ) (x y : E) :
    (k+1 : ℝ) * (⟪y, M.A k x⟫ - ⟪y, M.A (k+2) x⟫)
      ≤ 7/2 * (‖x‖^2 + ‖y‖^2) := by
  have h : ∀ i ∈ range (k+1), ⟪y,M.A k x⟫ - ⟪y,M.A (k+2) x⟫ ≤
      M.cost (M.A i x) + M.cost (M.A (k+1-1-i) (M.R y)) := by
    intro i hi
    have hi' := mem_range.mp hi
    have aux := M.once (M.A i x) (M.A (k-i) (M.R y))
    rw [M.transfer, M.transfer, M.reverse, ← M.shift, ← M.step i, ← M.step (i+1),
        ← M.shift, show k-i+i=k by omega, show k-i+(i+1+1)=k+2 by omega] at aux
    exact aux
  have s := sum_le_sum h
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, sum_add_distrib,
      sum_range_reflect (fun i => M.cost (M.A i (M.R y))) (k+1)] at s
  linarith [M.costs (k+1) x, M.costs (k+1) (M.R y), M.rnorm y]

lemma smooth (k : ℕ) (x : E) :
    (k+1 : ℝ)*‖M.Q (M.A k x)‖^2 ≤ 56/3 * ‖x‖^2 := by
  have hh : 3/4 * ‖M.Q (M.A k x)‖^2 ≤
      2*(⟪M.A k x, M.A k x⟫ - ⟪M.A k x, M.A (k+2) x⟫) := by
    rw [real_inner_self_eq_norm_sq]
    linarith [M.drop k x, M.drop (k+1) x, sq_nonneg ‖M.Q (M.A (k+1) x)‖,
      norm_sub_sq_real (M.A k x) (M.A (k+2) x), sq_nonneg ‖M.A k x - M.A (k+2) x‖]
  have h := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ k+1 by positivity)
  linarith [M.paired k x (M.A k x), M.contract k x]

theorem even_bound (k : ℕ) (f : E) :
    -(42:ℝ) * ‖f‖^2 ≤ (k+1 : ℝ)*⟪f, M.A (2*k) f⟫ := by
  let x := M.A k f
  let z := M.Q (M.A k x)
  let t : ℝ := k+1
  have id : ⟪f, M.A (2*k) f⟫ =
      ‖x‖^2 - 3/2 * ‖M.Q x‖^2 + 3/2 * ⟪f,z⟫ := by
    rw [two_mul, M.shift]
    have h := M.transferC k f x
    change ⟪M.C x,x⟫ = ⟪M.C f,M.A k x⟫ at h
    rw [C,C,inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
        M.proj x x, M.proj f (M.A k x), ← M.qright f (M.A k x),
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    change ⟪f, M.A k x⟫ = ‖x‖^2 - 3/2 * ‖M.Q x‖^2 + 3/2 * ⟪f,M.Q (M.A k x)⟫
    linarith
  have pos : 0 ≤ t := by unfold t; positivity
  have h := sq_nonneg ‖f + (t/14) • z‖
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg
      (div_nonneg pos (by norm_num))] at h
  have hs : t*‖z‖^2 ≤ 56/3 * ‖x‖^2 := M.smooth k x
  have hx : t*‖M.Q x‖^2 ≤ 56/3 * ‖f‖^2 := M.smooth k f
  rw [id]
  change -(42:ℝ) * ‖f‖^2 ≤ t * _
  linarith only [h, mul_le_mul_of_nonneg_left hs pos, hx, sq_nonneg ‖f‖]

#print axioms even_bound
end Model
end EvenPowers
