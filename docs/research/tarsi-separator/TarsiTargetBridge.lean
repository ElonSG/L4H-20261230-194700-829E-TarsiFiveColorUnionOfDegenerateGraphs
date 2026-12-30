import Target
import TarsiSeparator

namespace TarsiSeparator
open Finset
open scoped Classical

theorem sparseOrder_iff_sparse_univ {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    sparseOrder G k ↔ Sparse G k univ := by
  have eq (S : Finset V) (v : V) : ns G S v = S.filter (fun w => G.Adj v w) := by
    ext w
    unfold ns
    simp only [mem_filter]
  constructor
  · intro h S _ hS
    obtain ⟨v, hv, hd⟩ := h S hS
    exact ⟨v, hv, (eq S v).symm ▸ hd⟩
  · intro h S hS
    obtain ⟨v, hv, hd⟩ := h S (subset_univ S) hS
    exact ⟨v, hv, (eq S v) ▸ hd⟩

theorem targetLayers {V : Type} [Fintype V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj]
    (hF : sparseOrder F 1) (hD : sparseOrder D 2) :
    DecomposesOn (F ⊔ D) (fun b : Bool => if b then 2 else 1) univ := by
  refine ⟨fun b : Bool => if b then D else F, ?_, ?_⟩
  · intro b
    cases b
    · exact (sparseOrder_iff_sparse_univ F 1).mp hF
    · exact (sparseOrder_iff_sparse_univ D 2).mp hD
  · intro v _ w _
    rw [SimpleGraph.sup_adj]
    constructor
    · rintro (h|h)
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    · rintro ⟨i,h⟩
      cases i
      · exact Or.inl h
      · exact Or.inr h

#print axioms sparseOrder_iff_sparse_univ
#print axioms targetLayers
end TarsiSeparator
