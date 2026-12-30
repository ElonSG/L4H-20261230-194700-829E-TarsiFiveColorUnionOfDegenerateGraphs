import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace TarsiSeparator
open Finset

variable {V : Type} {G : SimpleGraph V} {k : ℕ}
open scoped Classical

noncomputable def ns (G : SimpleGraph V) (S : Finset V) (v : V) :=
  S.filter fun w => G.Adj v w

@[simp] private lemma mem_ns {S : Finset V} {v w : V} :
    w ∈ ns G S v ↔ w ∈ S ∧ G.Adj v w := by
  unfold ns
  exact mem_filter

def Sparse (G : SimpleGraph V) (k : ℕ) (A : Finset V) :=
  ∀ S ⊆ A, S.Nonempty → ∃ v ∈ S, (ns G S v).card ≤ k

def Core (G : SimpleGraph V) (k : ℕ) (S : Finset V) :=
  S.Nonempty ∧ ∀ v ∈ S, k < (ns G S v).card

private lemma obstruction {A : Finset V} (hn : ¬Sparse G k A) :
    ∃ S ⊆ A, Core G k S := by
  unfold Sparse at hn
  push Not at hn
  exact hn.imp fun _ h => h

private lemma mono {S T : Finset V} {v : V} (h : S ⊆ T) :
    ns G S v ⊆ ns G T v :=
  fun _ hw => mem_ns.mpr ⟨h (mem_ns.mp hw).1, (mem_ns.mp hw).2⟩

private lemma liftCore {H : SimpleGraph V} {S A : Finset V}
    (hs : Core H k S) (hg : Sparse G k A)
    (f : V → V) (hA : ∀ v ∈ S, f v ∈ A)
    (hinj : Set.InjOn f ↑S)
    (hedge : ∀ v ∈ S, ∀ w ∈ S, H.Adj v w → G.Adj (f v) (f w)) : False := by
  obtain ⟨u, hu, low⟩ := hg (S.image f) (image_subset_iff.mpr hA) (hs.1.image f)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  refine Nat.not_lt_of_le low (lt_of_lt_of_le (hs.2 v hv) ?_)
  apply card_le_card_of_injOn f _ (hinj.mono (show ↑(ns H S v) ⊆ (S : Set V)
    from fun _ h => (mem_ns.mp h).1))
  intro w hw
  obtain ⟨hw',he⟩ := mem_ns.mp hw
  exact mem_ns.mpr ⟨mem_image_of_mem f hw', hedge v hv w hw' he⟩

private lemma obstructionEnds {x y : V} {S A : Finset V}
    (hs : Core (G ⊔ SimpleGraph.edge x y) k S) (hg : Sparse G k A) (hsa : S ⊆ A) :
    x ∈ S ∧ y ∈ S := by
  obtain ⟨v,hv,hd⟩ := hg S hsa hs.1
  by_contra bad
  refine Nat.not_lt_of_le hd (lt_of_lt_of_le (hs.2 v hv) (card_le_card ?_))
  intro w hw
  obtain ⟨hw',he⟩ := mem_ns.mp hw
  refine mem_ns.mpr ⟨hw', ?_⟩
  rcases (SimpleGraph.sup_adj _ _ _ _).mp he with he'|he'
  · exact he'
  rcases ((SimpleGraph.edge_adj _ _ _ _).mp he').1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact False.elim (bad ⟨hv,hw'⟩)
  · exact False.elim (bad ⟨hw',hv⟩)

def merged (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧
    (G.Adj u v ∨ (u = x ∧ G.Adj y v) ∨ (v = x ∧ G.Adj u y))
  symm := ⟨by
    intro u v h
    rcases h with ⟨hne,hG|⟨hx,hG⟩|⟨hx,hG⟩⟩
    · exact ⟨hne.symm,Or.inl hG.symm⟩
    · exact ⟨hne.symm,Or.inr (Or.inr ⟨hx,hG.symm⟩)⟩
    · exact ⟨hne.symm,Or.inr (Or.inl ⟨hx,hG.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def replace (x y u : V) : V :=
  if u = x then y else u

private lemma replaceInj (x y : V) {S : Finset V} (hy : y ∉ S) :
    Set.InjOn (replace x y) ↑S := by
  intro u hu v hv h
  by_cases hux : u = x <;> by_cases hvx : v = x
  · exact hux.trans hvx.symm
  · simp [replace, hux, hvx] at h
    exact False.elim (hy (h.symm ▸ hv))
  · simp [replace, hux, hvx] at h
    exact False.elim (hy (h ▸ hu))
  · simpa [replace, hux, hvx] using h

private lemma mergedCoreEnds {x y : V} {S A B : Finset V}
    (hs : Core (merged G x y) k S) (hg : Sparse G k A)
    (hb : S ⊆ B.erase y) (hba : B ⊆ A) (hy : y ∈ B) :
    x ∈ S ∧ (∃ w ∈ S, w ≠ x ∧ G.Adj x w) ∧ (∃ w ∈ S, w ≠ x ∧ G.Adj y w) := by
  have hyS : y ∉ S := fun h => notMem_erase y B (hb h)
  have hx : x ∈ S := by
    by_contra hx
    apply liftCore hs hg id (fun v hv => hba (mem_of_mem_erase (hb hv))) (fun _ _ _ _ h => h)
    intro v hv w hw h
    rcases h.2 with he|⟨rfl,_⟩|⟨rfl,_⟩
    · exact he
    · exact False.elim (hx hv)
    · exact False.elim (hx hw)
  refine ⟨hx, ?_, ?_⟩
  · by_contra h
    refine liftCore hs hg (replace x y) ?_ (replaceInj x y hyS) ?_
    · intro v hv
      by_cases hvx : v = x
      · simpa [replace, hvx] using hba hy
      · simpa [replace, hvx] using hba (mem_of_mem_erase (hb hv))
    · intro v hv w hw he
      by_cases hvx : v = x <;> by_cases hwx : w = x
      · exact False.elim (he.1 (hvx.trans hwx.symm))
      · subst v
        have hnot : ¬G.Adj x w := fun ha => h ⟨w,hw,hwx,ha⟩
        simp [merged, hnot, hwx, Ne.symm hwx, replace] at he ⊢
        exact he
      · subst w
        have hnot : ¬G.Adj v x := fun ha => h ⟨v,hv,hvx,ha.symm⟩
        simp [merged, hnot, hvx, replace] at he ⊢
        exact he
      · simpa [merged, hvx, hwx, replace] using he.2
  · by_contra h
    refine liftCore hs hg id (fun v hv => hba (mem_of_mem_erase (hb hv)))
      (fun _ _ _ _ h' => h') ?_
    intro v hv w hw he
    rcases he.2 with he'|⟨rfl,he'⟩|⟨rfl,he'⟩
    · exact he'
    · exact False.elim (h ⟨w,hw,he.1.symm,he'⟩)
    · exact False.elim (h ⟨v,hv,he.1,he'.symm⟩)

private lemma enoughAtEnds {x y : V} {S : Finset V}
    (hs : Core (G ⊔ SimpleGraph.edge x y) k S) (hx : x ∈ S)
    (hn : ¬G.Adj x y) : k ≤ (ns G S x).card := by
  have hsub : ns (G ⊔ SimpleGraph.edge x y) S x ⊆ insert y (ns G S x) := by
    intro w hw
    obtain ⟨hw',he⟩ := mem_ns.mp hw
    rcases (SimpleGraph.sup_adj _ _ _ _).mp he with h|h
    · exact mem_insert_of_mem (mem_ns.mpr ⟨hw',h⟩)
    · rcases ((SimpleGraph.edge_adj _ _ _ _).mp h).1 with ⟨_,rfl⟩|⟨rfl,rfl⟩
      · exact mem_insert_self _ _
      · exact False.elim (((SimpleGraph.edge_adj _ _ _ _).mp h).2 rfl)
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (fun h => hn (mem_ns.mp h).2)] at hcard
  have hd := hs.2 x hx
  omega

private lemma enoughOffEnds {x y v : V} {S : Finset V}
    (hs : Core (G ⊔ SimpleGraph.edge x y) k S) (hv : v ∈ S)
    (hx : v ≠ x) (hy : v ≠ y) : k < (ns G S v).card := by
  refine lt_of_lt_of_le (hs.2 v hv) (card_le_card ?_)
  intro w hw
  obtain ⟨hw',he⟩ := mem_ns.mp hw
  refine mem_ns.mpr ⟨hw',?_⟩
  rcases (SimpleGraph.sup_adj _ _ _ _).mp he with h|h
  · exact h
  rcases ((SimpleGraph.edge_adj _ _ _ _).mp h).1 with ⟨h',_⟩|⟨h',_⟩
  · exact False.elim (hx h')
  · exact False.elim (hy h')

private lemma enoughOffMerge {x y v : V} {S A B : Finset V}
    (hs : Core (merged G x y) k S) (hv : v ∈ S)
    (hvx : v ≠ x) (hy : y ∉ S) (hyA : y ∈ A) (hSB : S ⊆ B) :
    k < (ns G (A ∪ B) v).card := by
  let f : V → V := fun w => if w = x ∧ ¬G.Adj v x then y else w
  have hinj : Set.InjOn f ↑S := by
    by_cases h : G.Adj v x
    · simp [f, h]
    · simp [f, h]
      exact replaceInj x y hy
  refine lt_of_lt_of_le (hs.2 v hv)
    (card_le_card_of_injOn f ?_ (hinj.mono (fun w hw => (mem_ns.mp hw).1)))
  intro w hw
  obtain ⟨hw',he⟩ := mem_ns.mp hw
  refine mem_ns.mpr ⟨?_, ?_⟩
  · by_cases h : w = x ∧ ¬G.Adj v x
    · simpa [f,h] using mem_union_left B hyA
    · simpa [f,h] using mem_union_right A (hSB hw')
  · by_cases h : w = x ∧ ¬G.Adj v x
    · obtain ⟨rfl, hn⟩ := h
      simpa [f, hn, merged, hvx] using he.2
    · simp [f, h]
      rcases he.2 with h'|⟨h',_⟩|⟨h',_⟩
      · exact h'
      · exact False.elim (hvx h')
      · subst w
        by_contra hn
        exact h ⟨rfl,hn⟩

/-- Sparse decompositions cannot be simultaneously obstructed by adding the separator
edge on one side and merging the separator vertices on the other side. -/
theorem separator (A B : Finset V) (x y : V)
    (hyB : y ∈ B)
    (hsep : ∀ w ∈ A, w ∈ B → w = x ∨ w = y)
    (hn : ¬G.Adj x y)
    (sparse : Sparse G k (A ∪ B))
    (badEdge : ¬Sparse (G ⊔ SimpleGraph.edge x y) k A) :
    Sparse (merged G x y) k (B.erase y) := by
  have hA : A ⊆ A ∪ B := subset_union_left
  have hB : B ⊆ A ∪ B := subset_union_right
  obtain ⟨S, hSA, hs⟩ := obstruction badEdge
  obtain ⟨hx, hy⟩ := obstructionEnds hs sparse (hSA.trans hA)
  by_contra badMerge
  obtain ⟨T,hTB,ht⟩ := obstruction badMerge
  obtain ⟨_, ⟨a, ha, hax, hea⟩, ⟨b, hb, hbx, heb⟩⟩ := mergedCoreEnds ht sparse hTB hB hyB
  have hT : T ⊆ B := hTB.trans (erase_subset _ _)
  have hTy : y ∉ T := fun h => notMem_erase y B (hTB h)
  have outside : ∀ w ∈ T, w ≠ x → w ∉ S := by
    intro w hw hwx hwS
    rcases hsep w (hSA hwS) (hT hw) with h|h
    · exact hwx h
    · exact hTy (h ▸ hw)
  have hsmall : S ∪ T ⊆ A ∪ B := union_subset (hSA.trans hA) (hT.trans hB)
  obtain ⟨v,hv,hLow⟩ := sparse (S ∪ T) hsmall (hs.1.mono subset_union_left)
  refine Nat.not_lt_of_le hLow ?_
  have endDegree : ∀ u w : V, k ≤ (ns G S u).card → w ∈ T → w ∉ S →
    G.Adj u w → k < (ns G (S ∪ T) u).card := by
    intro u w hk hw hnot he
    have hsub : insert w (ns G S u) ⊆ ns G (S ∪ T) u := by
      intro p hp
      rcases mem_insert.mp hp with rfl|hm
      · exact mem_ns.mpr ⟨mem_union_right S hw,he⟩
      · exact mono subset_union_left hm
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem (fun h => hnot (mem_ns.mp h).1)] at hcard
    omega
  by_cases hvx : v = x
  · subst v
    exact endDegree x a (enoughAtEnds hs hx hn) ha (outside a ha hax) hea
  by_cases hvy : v = y
  · subst v
    have hswap : Core (G ⊔ SimpleGraph.edge y x) k S := by
      rwa [SimpleGraph.edge_comm]
    exact endDegree y b (enoughAtEnds hswap hy (fun h => hn h.symm)) hb (outside b hb hbx) heb
  rcases mem_union.mp hv with hvS|hvT
  · exact lt_of_lt_of_le (enoughOffEnds hs hvS hvx hvy) (card_le_card (mono subset_union_left))
  · exact enoughOffMerge ht hvT hvx hTy hy (Subset.refl T)


/-- Layerwise extension across a two-vertex separator. On the left, restore the
separator edge in any layer that permits it. If no layer permits it, the
right-hand side can be contracted in every layer. -/
theorem layeredSeparator {I : Type} {V : Type} (L : I → SimpleGraph V)
    (d : I → ℕ) (A B : Finset V) (x y : V) (hyB : y ∈ B)
    (hsep : ∀ w ∈ A, w ∈ B → w = x ∨ w = y)
    (hn : ∀ i, ¬(L i).Adj x y)
    (hs : ∀ i, Sparse (L i) (d i) (A ∪ B)) :
    (∃ i, Sparse (L i ⊔ SimpleGraph.edge x y) (d i) A) ∨
    (∀ i, Sparse (merged (L i) x y) (d i) (B.erase y)) := by
  by_cases h : ∃ i, Sparse (L i ⊔ SimpleGraph.edge x y) (d i) A
  · exact Or.inl h
  · right
    intro i
    exact separator A B x y hyB hsep (hn i) (hs i) (fun hh => h ⟨i,hh⟩)

theorem criticalOrderBound (n e : ℕ)
    (hupper : e + 4 ≤ 3 * n)
    (hnonOre : 14 * n ≤ 5 * e + 4) : 16 ≤ n := by omega

#print axioms layeredSeparator
#print axioms criticalOrderBound


/-- A sparse-layer decomposition on the specified finite vertex set. -/
def DecomposesOn {I : Type} (G : SimpleGraph V) (d : I → ℕ) (A : Finset V) :=
  ∃ L : I → SimpleGraph V, (∀ i, Sparse (L i) (d i) A) ∧
    ∀ v ∈ A, ∀ w ∈ A, G.Adj v w ↔ ∃ i, (L i).Adj v w

theorem decomposesOn_separator {I : Type} (d : I → ℕ) (A B : Finset V) (x y : V)
    (hyB : y ∈ B)
    (hsep : ∀ w ∈ A, w ∈ B → w = x ∨ w = y)
    (hn : ¬G.Adj x y)
    (hdec : DecomposesOn G d (A ∪ B))
    (hx : x ∈ A ∪ B) :
    DecomposesOn (G ⊔ SimpleGraph.edge x y) d A ∨
    DecomposesOn (merged G x y) d (B.erase y) := by
  obtain ⟨L, hSparse, hEq⟩ := hdec
  have hA : A ⊆ A ∪ B := subset_union_left
  have hB : B ⊆ A ∪ B := subset_union_right
  have hNot i : ¬(L i).Adj x y :=
    fun h => hn ((hEq x hx y (hB hyB)).2 ⟨i,h⟩)
  rcases layeredSeparator L d A B x y hyB hsep hNot hSparse with ⟨j,hj⟩|hMerge
  · let Restored : I → SimpleGraph V := fun i =>
      if i = j then L i ⊔ SimpleGraph.edge x y else L i
    refine Or.inl ⟨Restored, ?_, ?_⟩
    · intro i
      by_cases h : i = j
      · simpa [Restored, h] using hj
      · simpa [Restored, h, Sparse] using fun (S : Finset V) (hS : S ⊆ A) =>
          hSparse i S (hS.trans hA)
    · intro v hv w hw
      rw [SimpleGraph.sup_adj, hEq v (hA hv) w (hA hw)]
      constructor
      · rintro (⟨i,h⟩|h)
        · refine ⟨i, ?_⟩
          by_cases hi : i = j
          · simp [Restored, hi, SimpleGraph.sup_adj, hi ▸ h]
          · simpa [Restored, hi] using h
        · exact ⟨j, by simpa [Restored, SimpleGraph.sup_adj] using Or.inr h⟩
      · rintro ⟨i,h⟩
        by_cases hi : i = j
        · subst i
          simp only [Restored, ite_true, SimpleGraph.sup_adj] at h
          exact h.imp (fun h' => ⟨j,h'⟩) id
        · left
          exact ⟨i, by simpa [Restored, hi] using h⟩
  · refine Or.inr ⟨fun i => merged (L i) x y, hMerge, ?_⟩
    intro v hv w hw
    have hvB := hB (mem_of_mem_erase hv)
    have hwB := hB (mem_of_mem_erase hw)
    have hy := hB hyB
    change v ≠ w ∧ _ ↔ ∃ i, v ≠ w ∧ _
    simp only [hEq v hvB w hwB, hEq y hy w hwB, hEq v hvB y hy]
    constructor
    · rintro ⟨hne, ⟨i,h⟩|⟨hx',i,h⟩|⟨hx',i,h⟩⟩
      · exact ⟨i,hne,Or.inl h⟩
      · exact ⟨i,hne,Or.inr (Or.inl ⟨hx',h⟩)⟩
      · exact ⟨i,hne,Or.inr (Or.inr ⟨hx',h⟩)⟩
    · rintro ⟨i,hne,h|⟨hx',h⟩|⟨hx',h⟩⟩
      · exact ⟨hne,Or.inl ⟨i,h⟩⟩
      · exact ⟨hne,Or.inr (Or.inl ⟨hx',i,h⟩)⟩
      · exact ⟨hne,Or.inr (Or.inr ⟨hx',i,h⟩)⟩

#print axioms decomposesOn_separator
end TarsiSeparator
