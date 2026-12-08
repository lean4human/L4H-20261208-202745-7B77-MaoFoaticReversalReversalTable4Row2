-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S3.Combinatorics.FundamentalBijection.MaoFoatic

open D5.S3.Combinatorics.FundamentalBijection

private theorem foataWord_eq {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    MaoTable4Row2.foataWord p = List.ofFn (fun i => MaoFoatic.foataForward p i) := by
  have hmax :
      (Finset.univ.filter fun x => ∀ y, p.SameCycle x y → y ≤ x) =
        Finset.univ.filter (MaoFoatic.IsCycleMax p) := by
    ext x
    simp [MaoFoatic.IsCycleMax]
  unfold MaoTable4Row2.foataWord
  rw [hmax]
  change MaoFoatic.canonicalWord p = _
  apply List.ext_getElem
  · simp [MaoFoatic.length_canonicalWord]
  · intro i hword hofFn
    rw [List.getElem_ofFn]
    rfl

private theorem foataWord_injective {n : ℕ} :
    Function.Injective (@MaoTable4Row2.foataWord n) := by
  intro p q h
  rw [foataWord_eq, foataWord_eq, List.ofFn_inj] at h
  exact MaoFoatic.foata.injective (Equiv.ext (congrFun h))

private theorem reverse_ofFn {n : ℕ} (w : Equiv.Perm (Fin (n + 1))) :
    (List.ofFn (fun i => w i)).reverse = List.ofFn (fun i => MaoFoatic.reversal w i) := by
  apply List.ext_getElem
  · simp
  · intro i hrev hofFn
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    change w _ = w (Fin.rev ⟨i, by simpa using hofFn⟩)
    congr 1
    apply Fin.ext
    simp [Fin.rev]

private theorem reversalReversal_eq {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    MaoTable4Row2.reversalReversal p = MaoFoatic.reversalReversal p := by
  let q := MaoFoatic.foataInverse (MaoFoatic.reversal (MaoFoatic.foataForward p))
  have hword : (MaoTable4Row2.foataWord p).reverse = MaoTable4Row2.foataWord q := by
    rw [foataWord_eq p, reverse_ofFn, foataWord_eq q]
    simp only [q, MaoFoatic.foataForward_foataInverse]
  change Fin.revPerm.trans (Function.invFun MaoTable4Row2.foataWord
    (MaoTable4Row2.foataWord p).reverse) = _
  rw [hword, Function.leftInverse_invFun foataWord_injective q]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n p
  rw [reversalReversal_eq]
  exact MaoFoatic.table4_row2 p
