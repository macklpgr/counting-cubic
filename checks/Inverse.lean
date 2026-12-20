import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/- Reverse multiplicity in Section 12. The code uses one coordinate
   per nonroot cycle position. At the first other reserve position it
   records the right tag in place of the left index. -/
namespace Reserve
variable {V : Type*}

structure Record (V : Type*) where
  old : V → Option V
  tag : V
  v : ℕ → V

-- r is the length of the whole directed cycle, l the used length.
-- Pad all unused positions i≥r by a. complete is any deterministic
-- choice of a permutation on the valid old matching and tag.
structure Valid (a : V) (r l : ℕ)
    (complete : (V → Option V) → V → V → V)
    (out : V → Option V) (x : Record V) : Prop where
  pos : 1 ≤ l
  le : l ≤ r
  root : x.v 0 = a
  pad : ∀ i, r ≤ i → x.v i = a
  unused : x.old a = none
  internal : ∀ i, 1 ≤ i → i < l → x.old (x.v i) = out (x.v (i-1))
  same : ∀ c, c ≠ a → (∀ i, 1 ≤ i → i < l → x.v i ≠ c) → x.old c = out c
  last : out (x.v (l-1)) = some (complete x.old x.tag (x.v l))
  fixed : complete x.old x.tag a = x.tag
  inj : Function.Injective (complete x.old x.tag)

def code (r l : ℕ) (x : Record V) (i : Fin (r-1)) :=
  if i.val+1=l then x.tag else x.v (i.val+1)

variable {a : V} {r l : ℕ} {complete : (V → Option V) → V → V → V}
    {out : V → Option V} {x y : Record V}

theorem recover (hx : Valid a r l complete out x) (hy : Valid a r l complete out y)
    (h : code r l x = code r l y) : x = y := by
  have pos := hx.pos
  have le := hx.le
  have same (i : ℕ) (ne : i ≠ l) : x.v i = y.v i := by
    by_cases z : i=0
    · subst i
      rw [hx.root,hy.root]
    by_cases u : r ≤ i
    · rw [hx.pad i u,hy.pad i u]
    have eq := congrFun h ⟨i-1,by omega⟩
    simpa [code, show i-1+1=i by omega,ne] using eq
  have old : x.old = y.old := by
    funext c
    by_cases ha : c=a
    · subst c
      rw [hx.unused,hy.unused]
    by_cases mem : ∃ i, 1 ≤ i ∧ i < l ∧ x.v i = c
    · obtain ⟨i,hi,hj,rfl⟩ := mem
      rw [hx.internal i hi hj, same i (by omega),hy.internal i hi hj,same (i-1) (by omega)]
    have no (i : ℕ) (hi : 1 ≤ i) (hj : i < l) : x.v i ≠ c :=
      fun e => mem ⟨i,hi,hj,e⟩
    rw [hx.same c ha no, hy.same c ha (fun i hi hj => by
      rw [← same i (by omega)]; exact no i hi hj)]
  have last : complete x.old x.tag (x.v l) = complete y.old y.tag (y.v l) := by
    apply Option.some.inj
    rw [← hx.last, ← hy.last, same (l-1) (by omega)]
  have tag : x.tag = y.tag := by
    by_cases full : r = l
    · rw [hx.pad _ (by omega),hy.pad _ (by omega),hx.fixed,hy.fixed] at last
      exact last
    have eq := congrFun h ⟨l-1,by omega⟩
    simpa [code,show l-1+1=l by omega] using eq
  rw [← old,← tag] at last
  have v : x.v = y.v := by
    funext i
    by_cases eq : i=l
    · subst i; exact hx.inj last
    exact same i eq
  cases x; cases y
  simp_all only

theorem inverse [Fintype V] (F : Finset (Record V))
    (ok : ∀ x ∈ F, Valid a r l complete out x) :
    F.card ≤ Fintype.card V ^ (r-1) := by
  classical
  have h : Set.InjOn (code r l) ↑F := fun _ hx _ hy eq => recover (ok _ hx) (ok _ hy) eq
  have key : F.card ≤ Fintype.card (Fin (r-1) → V) := by
    rw [← Finset.card_image_iff.mpr h]
    exact Finset.card_le_univ _
  simpa only [Fintype.card_fun, Fintype.card_fin] using key

#print axioms recover
#print axioms inverse
end Reserve
