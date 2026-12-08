import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-- Start each cycle at its largest label, order the cycles by increasing
largest labels, and concatenate them, including singleton cycles. -/
def MaoTable4Row2.foataWord {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) : List (Fin (n + 1)) :=
  let maxima := (Finset.univ.filter fun x => ∀ y, p.SameCycle x y → y ≤ x).sort (· ≤ ·)
  maxima.flatMap fun x => if p x = x then [x] else p.toList x

/-- Reverse the Foata word, take its inverse Foata image, and reverse the
positions of the resulting permutation. The reversed word has a unique
inverse image because Foata's map is a bijection onto permutation words. -/
noncomputable def MaoTable4Row2.reversalReversal {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 1)) :=
  Fin.revPerm.trans (Function.invFun foataWord (foataWord p).reverse)

/-- Integer indicator that position `i` is fixed. -/
def MaoTable4Row2.fix {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) : ℤ :=
  if p i = i then 1 else 0

/-- Peter Mao, Foatic Homomesy, Table 4 row 2. Paper size is N = n + 1,
with endpoint labels 1 and N represented by 0 and Fin.last n. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p : Equiv.Perm (Fin (n + 1))),
    MaoTable4Row2.fix p 0 - MaoTable4Row2.fix p (Fin.last n) =
      -MaoTable4Row2.fix p (Fin.last n) -
        (-MaoTable4Row2.fix (MaoTable4Row2.reversalReversal p) (Fin.last n))
