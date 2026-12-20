import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Sections 5 and 7. Candidate-dependent edge deletions are
   represented by separate relations E t. All search takes place in the
   common subcubic supergraph. -/
namespace PivotBalls
open Finset
variable {V : Type*} [DecidableEq V]

structure Frame (V : Type*) [DecidableEq V] where
  c : V → Finset V
  n : V → Finset V
  sub : ∀ x, c x ⊆ n x
  two : ∀ x, (c x).card = 2
  three : ∀ x, (n x).card ≤ 3
  rev : ∀ x y, y ∈ n x → x ∈ n y
  crev : ∀ x y, y ∈ c x → x ∈ c y

-- Ordinary walks. The start and value of a zero-step walk coincide.
inductive Walk (E : V → V → Prop) (s : V) : ℕ → V → Prop
| nil : Walk E s 0 s
| step {k u v} : Walk E s k u → E u v → Walk E s (k+1) v

-- Nonbacktracking walks of length k+1, with last edge (u,v).
inductive Arr (E : V → V → Prop) (s : V) : ℕ → V → V → Prop
| first {v} : E s v → Arr E s 0 s v
| step {k u v w} : Arr E s k u v → E v w → w ≠ u → Arr E s (k+1) v w

omit [DecidableEq V] in
theorem trim {s v : V} {E : V → V → Prop} {n : ℕ} (p : Walk E s n v) :
    (v = s ∧ n%2=0) ∨ ∃ k u, Arr E s k u v ∧ k+1 ≤ n ∧ (k+1)%2 = n%2 := by
  induction p with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @step n a b path e ih =>
    rcases ih with ⟨rfl, hp⟩ | ⟨k,u,hw,hl,hp⟩
    · exact .inr ⟨0,a,.first e, by omega, by omega⟩
    by_cases same : b = u
    · subst b
      cases hw with
      | first => exact .inl ⟨rfl, by omega⟩
      | @step l x y z old _ _ => exact .inr ⟨l,x,old,by omega,by omega⟩
    exact .inr ⟨k+1,a,.step hw e same,by omega,by omega⟩

namespace Frame
variable (G : Frame V)

-- Arcs reached by a walk with first edge on a layer. Collapsing two
-- prefixes to one state is harmless since only endpoints are counted.
def arcs (s : V) : ℕ → Finset (V × V)
  | 0 => (G.c s).image (fun v => (s,v))
  | k+1 => (arcs s k).biUnion fun e =>
      ((G.n e.2).erase e.1).image (fun v => (e.2,v))

lemma neigh (s : V) (k : ℕ) {e : V × V} (he : e ∈ G.arcs s k) : e.1 ∈ G.n e.2 := by
  cases k with
  | zero =>
    rw [arcs] at he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    exact G.rev s u (G.sub s hu)
  | succ k =>
    rw [arcs] at he
    obtain ⟨f,_,hm⟩ := mem_biUnion.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    exact G.rev _ _ (mem_erase.mp hv).2

lemma allCard (s : V) (k : ℕ) : (G.arcs s k).card ≤ 2^(k+1) := by
  induction k with
  | zero =>
    rw [arcs]
    exact card_image_le.trans (by rw [G.two]; decide)
  | succ k ih =>
    rw [arcs, pow_succ 2 (k+1)]
    refine (card_biUnion_le_card_mul _ _ 2 ?_).trans (Nat.mul_le_mul_right 2 ih)
    intro e he
    apply card_image_le.trans
    rw [card_erase_of_mem (G.neigh _ _ he)]
    have := G.three e.2
    omega

lemma reach {E : V → V → Prop} {s u v : V} {k : ℕ}
    (sub : ∀ x y, E x y → y ∈ G.n x) (start : ∀ y, E s y → y ∈ G.c s)
    (p : Arr E s k u v) : (u,v) ∈ G.arcs s k := by
  induction p with
  | @first v e =>
    rw [arcs]
    exact mem_image.mpr ⟨v,start v e,rfl⟩
  | @step k u v w p e ne ih =>
    rw [arcs]
    exact mem_biUnion.mpr ⟨(u,v),ih,mem_image.mpr ⟨w,mem_erase.mpr ⟨ne,sub v w e⟩,rfl⟩⟩

-- For each candidate t the endpoint is z t. Both matching incidences
-- at the original start and the intended endpoint are absent.
structure Tests (s : V) (T : Finset V) (z : V → V) (E : V → V → V → Prop) : Prop where
  sub : ∀ t ∈ T, ∀ x y, E t x y → y ∈ G.n x
  start : ∀ t ∈ T, ∀ y, E t s y → y ∈ G.c s
  last : ∀ t ∈ T, ∀ x, E t x (z t) → z t ∈ G.c x
  inj : Set.InjOn z ↑T

-- A pivot releases its predecessor. Around every potential release
-- the covering path contains both cycle edges at each neighbouring
-- vertex. In particular one cycle neighbour points to that vertex.
structure Rotations (s : V) (T : Finset V) (z : V → V) (E : V → V → V → Prop)
    extends G.Tests s T z E where
  deleted : ∀ t ∈ T, ∀ x, E t x t → x ∈ G.c t
  succ : V → V
  release : ∀ t ∈ T, succ (z t) = t
  intact : ∀ t ∈ T, ∀ u, z t ∈ G.c u → ∃ v ∈ G.c u, succ v = u

variable {s : V} {T : Finset V} {z : V → V} {E : V → V → V → Prop}

open Classical in
noncomputable def exactHits (s : V) (T : Finset V) (z : V → V)
    (E : V → V → V → Prop) (k : ℕ) : Finset V :=
  T.filter fun t => ∃ u, Arr (E t) s k u (z t)

open Classical in
noncomputable def ends (T : Finset V) (z : V → V) (E : V → V → V → Prop)
    (p : V × V) : Finset V :=
  T.filter fun t => E t p.1 p.2 ∧ E t p.2 (z t) ∧ z t ≠ p.1

variable {G} in
lemma one_end (h : G.Rotations s T z E) (p : V × V) :
    (ends T z E p).card ≤ 1 := by
  classical
  rcases p with ⟨a,u⟩
  let U := ends T z E (a,u)
  have ok (t) (ht : t ∈ U) : t ∈ T ∧ E t a u ∧ E t u (z t) ∧ z t ≠ a :=
    (mem_filter.mp ht)
  by_cases hn : U.Nonempty
  · obtain ⟨b,hb⟩ := hn
    have bad : ∃ v ∈ G.c u, ∀ t ∈ U, z t ≠ v := by
      by_cases ha : a ∈ G.c u
      · exact ⟨a,ha,fun t ht => (ok t ht).2.2.2⟩
      obtain ⟨v,hv,hvu⟩ := h.intact b (ok b hb).1 u
        (h.last b (ok b hb).1 u (ok b hb).2.2.1)
      refine ⟨v,hv,?_⟩
      intro t ht eq
      obtain ⟨ht',he,_⟩ := ok t ht
      have et : t = u := (h.release t ht').symm.trans ((congrArg h.succ eq).trans hvu)
      subst t
      exact ha (h.deleted u ht' a he)
    obtain ⟨v,hv,hbad⟩ := bad
    have sub : U ⊆ T := fun t ht => (ok t ht).1
    change U.card ≤ 1
    refine (card_le_card_of_injOn (s:=U) (t:=(G.c u).erase v) z ?_
      (fun _ ha _ hb hab => h.inj (sub ha) (sub hb) hab)).trans ?_
    · exact fun t ht => mem_erase.mpr ⟨hbad t ht,h.last t (sub ht) u (ok t ht).2.2.1⟩
    · rw [card_erase_of_mem hv,G.two]
  · change U.card ≤ 1
    rw [not_nonempty_iff_eq_empty.mp hn]; simp

variable {G} in
lemma first_count (h : G.Tests s T z E) : (exactHits s T z E 0).card ≤ 2 := by
  classical
  have sub : exactHits s T z E 0 ⊆ T := filter_subset _ _
  refine (card_le_card_of_injOn (t:=G.c s) z ?_
    (fun _ ha _ hb hab => h.inj (sub ha) (sub hb) hab)).trans (G.two s).le
  intro t ht
  obtain ⟨ht',u,hu⟩ := mem_filter.mp ht
  cases hu with
  | first e => exact h.start t ht' _ e

variable {G} in
lemma tail_count (h : G.Rotations s T z E) (k : ℕ) :
    (exactHits s T z E (k+1)).card ≤ 2^(k+1) := by
  classical
  have sub : exactHits s T z E (k+1) ⊆ (G.arcs s k).biUnion (ends T z E) := by
    intro t ht
    obtain ⟨ht',u,hu⟩ := mem_filter.mp ht
    cases hu with
    | @step _ a _ _ prev e ne =>
      have inA := G.reach (h.sub t ht') (h.start t ht') prev
      have inc : E t a u := by cases prev <;> assumption
      exact mem_biUnion.mpr ⟨(a,u),inA,mem_filter.mpr ⟨ht',inc,e,ne⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 1
    (fun p _ => one_end h p)).trans ?_)
  simpa using G.allCard s k

-- The tests below include all odd walks, with repetitions permitted.
-- For opposite colours in bipartite graphs this is ordinary distance.
def Near (E : V → V → Prop) (s x : V) (r : ℕ) : Prop :=
  ∃ n, n ≤ r ∧ n%2=1 ∧ Walk E s n x

open Classical in
noncomputable def ball (s : V) (T : Finset V) (z : V → V)
    (E : V → V → V → Prop) (r : ℕ) : Finset V :=
  T.filter fun t => Near (E t) s (z t) r

lemma reduce (s : V) (T : Finset V) (z : V → V) (E : V → V → V → Prop) (k : ℕ) :
    ball s T z E (2*k+1) ⊆ (range (k+1)).biUnion fun i => exactHits s T z E (2*i) := by
  classical
  intro t ht
  obtain ⟨ht',n,hle,hodd,walk⟩ := mem_filter.mp ht
  rcases trim walk with h | ⟨l,u,hu,hl,hp⟩
  · omega
  have eq : 2*(l/2)=l := by omega
  exact mem_biUnion.mpr ⟨l/2,mem_range.mpr (by omega),by
    rw [eq]; exact mem_filter.mpr ⟨ht',u,hu⟩⟩

lemma sumstep (s : V) (T : Finset V) (z : V → V) (E : V → V → V → Prop)
    (k : ℕ) : (ball s T z E (2*k+1)).card ≤
    ∑ i ∈ range (k+1), (exactHits s T z E (2*i)).card :=
  (card_le_card (reduce s T z E k)).trans card_biUnion_le

variable {G} in
theorem pivot_ball (h : G.Rotations s T z E) (k : ℕ) :
    3 * (ball s T z E (2*k+1)).card ≤ 4^(k+1)+2 := by
  suffices 3 * (∑ i ∈ range (k+1), (exactHits s T z E (2*i)).card) ≤ 4^(k+1)+2 by
    exact (Nat.mul_le_mul_left 3 (sumstep s T z E k)).trans this
  induction k with
  | zero =>
    simp only [sum_range_succ,sum_range_zero,zero_add,mul_zero]
    have := first_count h.toTests
    omega
  | succ k ih =>
    rw [sum_range_succ,pow_succ 4 (k+1)]
    have ha := tail_count h (2*k+1)
    rw [show 2*k+1+1=2*(k+1) by omega,pow_mul] at ha
    norm_num at ha
    linarith

open Classical in
noncomputable def y (S : Finset V) (z : V → V) (D : V → V → V → V → Prop)
    (r : ℕ) (t : V) :=
  (S.filter fun s => Near (D s t) s (z t) r).card

-- Inequality (4), including the sum over targets in different test graphs.
-- r=2k+1, 4^(k+1) = 2·2^r. Only path predecessor data are shared
-- across t. Even the parent subcubic graph may vary with s.
theorem rotation_sum (S T : Finset V) (z : V → V) (D : V → V → V → V → Prop)
    (F : V → Frame V) (h : ∀ s ∈ S, Nonempty ((F s).Rotations s T z (D s))) (k : ℕ) :
    3 * (∑ t ∈ T, y S z D (2*k+1) t) ≤ S.card * (4^(k+1)+2) := by
  classical
  have swap : (∑ t ∈ T, y S z D (2*k+1) t) =
      ∑ s ∈ S, (ball s T z (D s) (2*k+1)).card := by
    have co (U : Finset V) (p : V → Prop) [DecidablePred p] :
        (U.filter p).card = ∑ x ∈ U, if p x then 1 else 0 := by
      rw [← sum_filter]; simp
    simp only [y,ball,co]
    rw [sum_comm]
  rw [swap, mul_sum]
  exact (sum_le_sum (fun s hs => pivot_ball (h s hs).some k)).trans_eq
    (sum_const_nat (fun _ _ => rfl))

-- The separate cost D_* for single-edge exclusions. Retain just the
-- arcs ending at a cycle edge. The two transition counts are exact
-- upper bounds even if arcs reached by different paths coincide.
def layer (s : V) (k : ℕ) := (G.arcs s k).filter fun p => p.1 ∈ G.c p.2
def other (s : V) (k : ℕ) := (G.arcs s k).filter fun p => p.1 ∉ G.c p.2

lemma even_step (s : V) (k : ℕ) :
    (G.layer s (k+1)).card ≤ (G.layer s k).card + 2*(G.other s k).card := by
  let f := fun p : V × V => ((G.c p.2).erase p.1).image fun x => (p.2,x)
  have sub : G.layer s (k+1) ⊆ (G.layer s k).biUnion f ∪ (G.other s k).biUnion f := by
    intro p hp
    obtain ⟨parent,hc⟩ := mem_filter.mp hp
    rw [arcs] at parent
    obtain ⟨a,ha,hb⟩ := mem_biUnion.mp parent
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    have hh : (a.2,v) ∈ f a := mem_image.mpr
      ⟨v,mem_erase.mpr ⟨(mem_erase.mp hv).1,G.crev v a.2 hc⟩,rfl⟩
    by_cases j : a.1 ∈ G.c a.2
    · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,j⟩,hh⟩))
    · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,j⟩,hh⟩))
  have h1 : ((G.layer s k).biUnion f).card ≤ (G.layer s k).card * 1 := by
    apply card_biUnion_le_card_mul
    intro a ha
    apply card_image_le.trans
    rw [card_erase_of_mem (mem_filter.mp ha).2,G.two]
  have h2 : ((G.other s k).biUnion f).card ≤ (G.other s k).card * 2 := by
    apply card_biUnion_le_card_mul
    intro a _
    exact card_image_le.trans ((card_le_card (erase_subset _ _)).trans (G.two _).le)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

lemma other_step (s : V) (k : ℕ) :
    (G.other s (k+1)).card ≤ (G.layer s k).card := by
  let f := fun p : V × V => (G.n p.2 \ G.c p.2).image fun x => (p.2,x)
  have few (a : V) : (G.n a \ G.c a).card ≤ 1 := by
    rw [card_sdiff_of_subset (G.sub _), G.two]
    have := G.three a
    omega
  have sub : G.other s (k+1) ⊆ (G.layer s k).biUnion f := by
    intro p hp
    obtain ⟨parent,hc⟩ := mem_filter.mp hp
    rw [arcs] at parent
    obtain ⟨a,ha,hb⟩ := mem_biUnion.mp parent
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    have miss : v ∉ G.c a.2 := fun h => hc (G.crev a.2 v h)
    have vm := mem_sdiff.mpr ⟨(mem_erase.mp hv).2,miss⟩
    have used : a.1 ∈ G.c a.2 := by
      by_contra hn
      exact (mem_erase.mp hv).1 (card_le_one.mp (few a.2) v vm _
        (mem_sdiff.mpr ⟨G.neigh _ _ ha,hn⟩))
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,used⟩,mem_image.mpr ⟨v,vm,rfl⟩⟩
  refine (card_le_card sub).trans ?_
  simpa using card_biUnion_le_card_mul (G.layer s k) f 1
    (fun a _ => card_image_le.trans (few a.2))

lemma odd_pair (s : V) (k : ℕ) :
    3*(G.layer s (2*k)).card ≤ 4 * 4^k + 2 ∧
    3*(G.other s (2*k)).card + 2 ≤ 2 * 4^k := by
  induction k with
  | zero =>
    have h : G.other s 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨hp,hn⟩ := mem_filter.mp ha
      rw [arcs] at hp
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
      exact hn (G.crev s v hv)
    have hi : (G.layer s 0).card ≤ 2 :=
      (card_le_card (filter_subset _ _)).trans (G.allCard s 0)
    simp only [mul_zero, h, card_empty, pow_zero]
    omega
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,pow_succ]
    have h1 := G.even_step s (2*k)
    have h2 := G.other_step s (2*k)
    have h3 := G.even_step s (2*k+1)
    have h4 := G.other_step s (2*k+1)
    omega

variable {G} in
lemma last_cycle (h : G.Tests s T z E) (k : ℕ) :
    (exactHits s T z E k).card ≤ (G.layer s k).card := by
  classical
  have sub : exactHits s T z E k ⊆ T := filter_subset _ _
  refine (card_le_card_of_injOn (t:=(G.layer s k).image Prod.snd) z ?_
    (fun _ ha _ hb hab => h.inj (sub ha) (sub hb) hab)).trans card_image_le
  intro t ht
  obtain ⟨hm,a,ha⟩ := mem_filter.mp ht
  have inc : E t a (z t) := by cases ha <;> assumption
  have member := G.reach (h.sub t hm) (h.start t hm) ha
  exact mem_image.mpr ⟨(a,z t),mem_filter.mpr ⟨member,G.crev _ _ (h.last t hm a inc)⟩,rfl⟩

-- Inequality (3), the single-edge term. With h = 2*k+4 the RHS is 2^h+3h-10.
variable {G} in
theorem switch_ball (h : G.Tests s T z E) (k : ℕ) :
    9 * (ball s T z E (2*k+1)).card ≤ 4^(k+2)+6*k+2 := by
  suffices 9 * (∑ i ∈ range (k+1), (exactHits s T z E (2*i)).card) ≤ 4^(k+2)+6*k+2 by
    exact (Nat.mul_le_mul_left 9 (sumstep s T z E k)).trans this
  induction k with
  | zero =>
    simp only [sum_range_succ,sum_range_zero,zero_add,mul_zero]
    have := first_count h
    omega
  | succ k ih =>
    rw [sum_range_succ,pow_succ 4 (k+2),pow_succ 4 (k+1)]
    have hl := (G.odd_pair s (k+1)).1
    have hh := last_cycle h (2*(k+1))
    rw [pow_succ 4 (k+1)] at ih
    omega

-- The size of the useful set, including both removals. Use an integer
-- threshold p/q for Y. For c = 4 one can take p=2, q=3·4^r, r steps to go.
def quiet (T : Finset V) (Y : V → ℕ) (p q J : ℕ) : Finset V :=
  T.filter fun t => q * Y t ≤ p * J

lemma discard (T : Finset V) (Y : V → ℕ) {p q J A : ℕ}
    (hJ : 0 < J) (mass : 3 * (∑ t ∈ T, Y t) ≤ J * A) :
    3*p*(T \ quiet T Y p q J).card ≤ q*A := by
  let U := T \ quiet T Y p q J
  have cost (t : V) (ht : t ∈ U) : p*J ≤ q*Y t := by
    apply le_of_not_ge
    exact fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,h⟩)
  have lo : U.card * (p*J) ≤ q * (∑ t ∈ T, Y t) := by
    calc
      _ = ∑ _ ∈ U, p*J := by simp
      _ ≤ ∑ t ∈ U, q*Y t := sum_le_sum cost
      _ ≤ ∑ t ∈ T, q*Y t := sum_le_sum_of_subset (sdiff_subset)
      _ = _ := by rw [mul_sum]
  apply Nat.le_of_mul_le_mul_left _ hJ
  change J*(3*p*U.card) ≤ J*(q*A)
  calc
    _ = 3*(U.card*(p*J)) := by ring
    _ ≤ 3*(q*(∑ t ∈ T, Y t)) := Nat.mul_le_mul_left _ lo
    _ = q*(3*(∑ t ∈ T, Y t)) := by ring
    _ ≤ q*(J*A) := Nat.mul_le_mul_left _ mass
    _ = _ := by ring

variable {G} in
theorem choose_pivots (S : Finset V) (D : V → V → V → V → Prop)
    (F : V → Frame V) (h : ∀ s ∈ S, Nonempty ((F s).Rotations s T z (D s)))
    (start : G.Tests s T id E) (hS : 0 < S.card) (p q K k : ℕ) :
    let U := quiet T (y S z D (2*k+1)) p q S.card \ ball s T id E (2*K+1)
    9*p*T.card ≤ 9*p*U.card + p*(4^(K+2)+6*K+2) + 3*q*(4^(k+1)+2) := by
  let Q := quiet T (y S z D (2*k+1)) p q S.card
  let B := ball s T id E (2*K+1)
  have hq : Q ⊆ T := filter_subset _ _
  have size : T.card ≤ (Q \ B).card + B.card + (T \ Q).card := by
    have hh := card_sdiff_of_subset hq
    have hle := card_le_card hq
    have hu : Q ⊆ (Q \ B) ∪ B := by
      intro a ha
      by_cases hb : a ∈ B
      · exact mem_union.mpr (.inr hb)
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨ha,hb⟩))
    have := (card_le_card hu).trans (card_union_le _ _)
    omega
  have bad : 3*p*(T \ Q).card ≤ q*(4^(k+1)+2) :=
    discard T _ hS (rotation_sum S T z D F h k)
  have single : 9*B.card ≤ 4^(K+2)+6*K+2 := switch_ball start K
  change 9*p*T.card ≤ 9*p*(Q \ B).card + _ + _
  linarith only [Nat.mul_le_mul_left (9*p) size, Nat.mul_le_mul_left p single, bad]

-- An explicit sufficient slack condition for the m/20 assertion at c = 4.
-- K=(h-4)/2, r=number of subsequent intermediate steps.
variable {G} in
theorem twentieth (S : Finset V) (D : V → V → V → V → Prop)
    (F : V → Frame V) (h : ∀ s ∈ S, Nonempty ((F s).Rotations s T z (D s)))
    (start : G.Tests s T id E) (hS : 0 < S.card) (m K k r : ℕ)
    (hr : k+r=K)
    (fresh : 999*m ≤ 1000*T.card)
    (slack : 100*(4^(K+2)+6*K+2) ≤ 401*m)
    (tail : 1000*(4^(K+1)+2*4^r) ≤ 1002*m) :
    m ≤ 20*(quiet T (y S z D (2*k+1)) 2 (3*4^r) S.card \ ball s T id E (2*K+1)).card := by
  have est := choose_pivots S D F h start hS 2 (3*4^r) K k
  dsimp only at est
  have ht : 1000*4^r*(4^(k+1)+2) ≤ 1002*m := by
    rw [show K+1 = r+(k+1) by omega, pow_add] at tail
    linarith
  linarith only [fresh,slack,ht,est]

#print axioms pivot_ball
#print axioms rotation_sum
#print axioms switch_ball
#print axioms choose_pivots
#print axioms twentieth
end Frame
end PivotBalls
