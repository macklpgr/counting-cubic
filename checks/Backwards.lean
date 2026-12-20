import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The cut-to-cycles argument in Section 12, with integer parameters.
   D v is the set of predecessors of v. F v is the set of indices
   conflicting with v and includes v. Vertices are listed backwards,
   omitting the root. Distinct lists count distinct rooted cycles. -/
namespace Backwards
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]
local notation "J" => Fintype.card V

structure Data (V : Type*) [DecidableEq V] [Fintype V] where
  D : V → Finset V
  F : V → Finset V
  p : V
  d : ℕ
  b : ℕ
  K : ℕ
  small : ∀ v, K*(F v).card ≤ b
  self : ∀ v, v ∈ F v
  enough : Fintype.card V ≤ K*(2*b)
  bound : b ≤ d
  pos : 0 < d
  incoming : 2*d ≤ (D p).card
  outgoing : 2*d ≤ (univ.filter fun v => p ∈ D v).card
  cut : ∀ S : Finset V, d ≤ S.card → d ≤ Sᶜ.card →
      5*b*Fintype.card V ≤ ∑ v ∈ Sᶜ, (D v ∩ S).card

namespace Data
variable (A : Data V)

include A in
lemma jpos : 0 < J := Fintype.card_pos_iff.mpr ⟨A.p⟩

lemma Kpos : 1 ≤ A.K := by
  have h := A.enough
  have j := A.jpos
  by_contra! hz
  rw [show A.K = 0 by omega,zero_mul] at h
  omega

lemma small₁ (v : V) : (A.F v).card ≤ A.b :=
  le_trans (Nat.le_mul_of_pos_left _ A.Kpos) (A.small v)

lemma bd : A.b ≤ J := by
  have h := (A.incoming.trans (card_le_univ _))
  have := A.bound
  omega

def start := (univ.filter fun v => A.p ∈ A.D v) \ A.F A.p
def add (S : Finset V) :=
  (Sᶜ.filter fun v => 2*A.b ≤ (A.D v ∩ S).card) \ A.F A.p

def reach : ℕ → Finset V
  | 0 => A.start
  | i+1 => reach i ∪ A.add (reach i)

omit [Fintype V] in
lemma loss (s t : Finset V) : s.card ≤ (s \ t).card + t.card := by
  have h := card_sdiff_add_card_inter s t
  have g : (s ∩ t).card ≤ t.card := card_le_card inter_subset_right
  omega

lemma many (S : Finset V) (lo : A.d ≤ S.card) (hi : A.d ≤ Sᶜ.card) :
    2*A.b ≤ (A.add S).card := by
  let f := fun v => (A.D v ∩ S).card
  let M := Sᶜ.filter fun v => 2*A.b ≤ f v
  have at_most : (∑ v ∈ M, f v) ≤ M.card * J := by
    simpa using sum_le_card_nsmul M f J (fun _ _ => card_le_univ _)
  let N := Sᶜ.filter fun v => ¬ 2*A.b ≤ f v
  have rest : (∑ v ∈ N, f v) ≤ J*(2*A.b) := by
    have h : (∑ v ∈ N, f v) ≤ N.card * (2*A.b) := by
      simpa using sum_le_card_nsmul N f (2*A.b)
        (fun v hv => (lt_of_not_ge (mem_filter.mp hv).2).le)
    exact h.trans (Nat.mul_le_mul_right _ (card_le_univ _))
  have sum : (∑ v ∈ M, f v) + (∑ v ∈ N, f v) = ∑ v ∈ Sᶜ, f v :=
    sum_filter_add_sum_filter_not _ _ _
  have hcut : 5*A.b*J ≤ ∑ v ∈ Sᶜ, f v := A.cut _ lo hi
  have lt : 3*A.b ≤ M.card := by
    apply Nat.le_of_mul_le_mul_right _ A.jpos
    linarith
  have h := loss M (A.F A.p)
  have hs := A.small₁ A.p
  change 2*A.b ≤ (M \ A.F A.p).card
  omega

lemma grows (k : ℕ) :
    A.d ≤ (A.reach k).card ∧
    ((A.reach k)ᶜ.card < A.d ∨ A.d + k*(2*A.b) ≤ (A.reach k).card) := by
  induction k with
  | zero =>
    have h := loss (univ.filter fun v => A.p ∈ A.D v) (A.F A.p)
    have hs := A.small₁ A.p
    have ht := A.outgoing
    have hb := A.bound
    rw [reach,start]
    omega
  | succ k ih =>
    have dis : Disjoint (A.reach k) (A.add (A.reach k)) := by
      apply disjoint_left.mpr
      intro v hv hx
      exact (mem_compl.mp (mem_filter.mp (mem_sdiff.mp hx).1).1) hv
    have ident : (A.reach (k+1)).card = (A.reach k).card + (A.add (A.reach k)).card := by
      rw [reach,card_union_of_disjoint dis]
    have cc := card_compl_add_card (A.reach k)
    have cd := card_compl_add_card (A.reach (k+1))
    rw [Nat.succ_mul]
    by_cases hi : A.d ≤ (A.reach k)ᶜ.card
    · have hm := A.many _ ih.1 hi
      omega
    · omega

lemma last_many : A.d ≤ (A.D A.p ∩ A.reach A.K).card := by
  have h := A.grows A.K
  have hJ := card_le_univ (A.reach A.K)
  have hK := A.enough
  have hp := A.pos
  have hD := A.incoming
  have i := card_sdiff_add_card_inter (A.D A.p) (A.reach A.K)
  have le : (A.D A.p \ A.reach A.K).card ≤ (A.reach A.K)ᶜ.card :=
    card_le_card (fun _ hv => mem_compl.mpr (mem_sdiff.mp hv).2)
  omega

-- Each step avoids all conflicts with the already chosen suffix.
inductive Trace : Finset V → V → List V → Prop where
  | start {U v} : A.p ∈ A.D v → v ∉ A.F A.p → v ∉ U → Trace U v [v]
  | step {U v u l} : u ∈ A.D v → v ∉ A.F A.p → v ∉ U →
      Trace (U ∪ A.F v) u l → Trace U v (v :: l)

lemma head {U v l} (h : A.Trace U v l) : l.head? = some v := by
  cases h <;> rfl

def wt (n : ℕ) (l : List V) := J ^ (n-l.length)

lemma aggregate {U : Finset V} (T : Finset V) (W : V → Finset (List V))
    (n m : ℕ) (good : ∀ v ∈ T, ∀ l ∈ W v, A.Trace U v l)
    (mass : ∀ v ∈ T, m ≤ ∑ l ∈ W v, wt n l) :
    T.card*m ≤ ∑ l ∈ T.biUnion W, wt n l := by
  have hd : (↑T : Set V).PairwiseDisjoint W := by
    intro v hv u hu ne
    apply disjoint_left.mpr
    intro l hl hh
    exact ne (Option.some.inj ((A.head (good _ hv l hl)).symm.trans (A.head (good _ hu l hh))))
  rw [sum_biUnion hd]
  simpa using sum_le_sum mass

lemma leaves (k : ℕ) (U : Finset V)
    (strong : A.K * U.card ≤ (A.K-k)*A.b)
    (hk : k ≤ A.K) (v : V) (rv : v ∈ A.reach k) (uv : v ∉ U) :
    ∃ W : Finset (List V),
      (∀ l ∈ W, A.Trace U v l ∧ l.length ≤ k+1) ∧
      A.b^k ≤ ∑ l ∈ W, wt (k+1) l := by
  induction k generalizing v U with
  | zero =>
    rw [reach,start] at rv
    obtain ⟨hp,hv⟩ := mem_sdiff.mp rv
    refine ⟨{[v]},?_,?_⟩
    · intro l hl
      obtain rfl := mem_singleton.mp hl
      exact ⟨.start (mem_filter.mp hp).2 hv uv, le_rfl⟩
    · simp [wt]
  | succ k ih =>
    rw [reach] at rv
    rcases mem_union.mp rv with old | fresh
    · have bs := Nat.mul_le_mul_right A.b (show A.K-(k+1) ≤ A.K-k by omega)
      obtain ⟨W,hW,mass⟩ := ih U (strong.trans bs) (by omega) v old uv
      refine ⟨W,fun l hl => ⟨(hW _ hl).1, (hW _ hl).2.trans (by omega)⟩,?_⟩
      have eq : ∀ l ∈ W, wt (k+1+1) l = wt (k+1) l * J := by
        intro l hl
        have := (hW _ hl).2
        unfold wt
        rw [show k+1+1-l.length = k+1-l.length+1 by omega,pow_succ]
      rw [sum_congr rfl eq,← sum_mul,pow_succ]
      exact Nat.mul_le_mul mass A.bd
    · obtain ⟨f,hp⟩ := mem_sdiff.mp fresh
      have higher : 2*A.b ≤ (A.D v ∩ A.reach k).card := (mem_filter.mp f).2
      let U' := U ∪ A.F v
      have cost := card_union_le U (A.F v)
      have paid : A.K*U'.card ≤ (A.K-k)*A.b := by
        have bound := Nat.mul_le_mul_left A.K cost
        rw [Nat.mul_add] at bound
        rw [show A.K-k=A.K-(k+1)+1 by omega,Nat.succ_mul]
        exact bound.trans (Nat.add_le_add strong (A.small _))
      have lim : U'.card ≤ A.b := by
        apply Nat.le_of_mul_le_mul_left _ A.Kpos
        exact paid.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))
      let T := (A.D v ∩ A.reach k) \ U'
      have ht : A.b ≤ T.card := by
        have h := loss (A.D v ∩ A.reach k) U'
        unfold T
        omega
      have pre (u) (hu : u ∈ T) := ih U' paid (by omega) u
        (mem_inter.mp (mem_sdiff.mp hu).1).2 (mem_sdiff.mp hu).2
      choose! W cover mass using pre
      let joined := T.biUnion W
      refine ⟨joined.image (List.cons v),?_,?_⟩
      · intro l hl
        obtain ⟨l,hmem,rfl⟩ := mem_image.mp hl
        obtain ⟨u,hu,hlu⟩ := mem_biUnion.mp hmem
        have arc := (mem_inter.mp (mem_sdiff.mp hu).1).1
        have cc := cover u hu l hlu
        exact ⟨.step arc hp uv cc.1, Nat.succ_le_succ cc.2⟩
      · rw [sum_image (show Set.InjOn (List.cons v) ↑joined from
          fun _ _ _ _ h => (List.cons.inj h).2), pow_succ, Nat.mul_comm]
        have eq : ∀ l ∈ joined, wt (k+1+1) (v::l) = wt (k+1) l := by
          intro l _
          simp [wt]
        rw [sum_congr rfl eq]
        exact (Nat.mul_le_mul_right _ ht).trans
          (A.aggregate T W (k+1) (A.b^k) (fun u hu l hl => (cover u hu l hl).1) mass)

-- A Trace with v ∈ D p closes via v → p. The integer weight for
-- length r=1+l.length is J^(K+1) times J^(1-r).
theorem cycle_mass :
    ∃ W : Finset (List V),
      (∀ l ∈ W, l.length ≤ A.K+1 ∧ ∃ v ∈ A.D A.p, A.Trace ∅ v l) ∧
      A.d*A.b^A.K ≤ ∑ l ∈ W, wt (A.K+1) l := by
  let T := A.D A.p ∩ A.reach A.K
  have pre (v) (hv : v ∈ T) := A.leaves A.K ∅ (by simp) (by omega) v
    (mem_inter.mp hv).2 (notMem_empty _)
  choose! W cover mass using pre
  refine ⟨T.biUnion W,?_,?_⟩
  · intro l hl
    obtain ⟨v,hv,hlv⟩ := mem_biUnion.mp hl
    exact ⟨(cover v hv l hlv).2,v,(mem_inter.mp hv).1,(cover v hv l hlv).1⟩
  · exact (Nat.mul_le_mul_right _ A.last_many).trans
      (A.aggregate T W (A.K+1) (A.b^A.K) (fun u hu l hl => (cover u hu l hl).1) mass)

lemma clean {U v l} (h : A.Trace U v l) :
    l.Nodup ∧ A.p ∉ l ∧ (∀ x ∈ l, x ∉ U) ∧
      l.Pairwise (fun a b => b ∉ A.F a) := by
  induction h with
  | @start U v d hp hv =>
    have ne : v ≠ A.p := fun e => hp (e ▸ A.self _)
    simp [ne.symm, hv]
  | @step U v u l d hp hv tail ih =>
    have ne : v ≠ A.p := fun e => hp (e ▸ A.self _)
    have avoid (x) (hx : x ∈ l) := not_or.mp (mt mem_union.mpr (ih.2.2.1 x hx))
    have n : v ∉ l := fun hv' => (avoid v hv').2 (A.self _)
    refine ⟨List.nodup_cons.mpr ⟨n,ih.1⟩,?_,?_,
      List.pairwise_cons.mpr ⟨fun x hx => (avoid x hx).2,ih.2.2.2⟩⟩
    · simp [ne.symm,ih.2.1]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hl
      · exact hv
      · exact (avoid _ hl).1

#print axioms cycle_mass
#print axioms clean
end Data
end Backwards
