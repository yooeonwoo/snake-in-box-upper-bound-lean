module

public import SnakeInBoxUpper.Defs
import Mathlib

namespace SnakeInBox

open SimpleGraph symmDiff

section Proof

private lemma hypercube_adj_iff {n : ℕ} (a b : Finset (Fin n)) :
    (Hypercube n).Adj a b ↔ (a ∆ b).card = 1 := by
  simp only [Hypercube, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · rwa [symmDiff_comm] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp at h

private instance instDecidableRelHypercubeAdj (n : ℕ) : DecidableRel (Hypercube n).Adj :=
  fun a b => decidable_of_iff ((a ∆ b).card = 1) (hypercube_adj_iff a b).symm

private lemma hypercube_adj_flip {n : ℕ} (a : Finset (Fin n)) (i : Fin n) :
    (Hypercube n).Adj a (a ∆ {i}) := by
  rw [hypercube_adj_iff]
  have : a ∆ (a ∆ {i}) = {i} := by
    ext x; simp
  rw [this, Finset.card_singleton]

private lemma hypercube_adj_exists_flip {n : ℕ} {a b : Finset (Fin n)}
    (h : (Hypercube n).Adj a b) : ∃ i : Fin n, b = a ∆ {i} := by
  rw [hypercube_adj_iff, Finset.card_eq_one] at h
  rcases h with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  ext x
  have hx := Finset.ext_iff.mp hi x
  simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hx ⊢
  tauto

private lemma hypercube_adj_card_parity {n : ℕ} {a b : Finset (Fin n)}
    (h : (Hypercube n).Adj a b) : (a.card + 1) % 2 = b.card % 2 := by
  rcases hypercube_adj_exists_flip h with ⟨i, rfl⟩
  by_cases hi : i ∈ a
  · have hEq : a ∆ {i} = a.erase i := by
      ext x
      by_cases hxi : x = i
      · subst hxi; simp [Finset.mem_symmDiff, hi]
      · simp [Finset.mem_symmDiff, hxi]
    rw [hEq, Finset.card_erase_of_mem hi]
    have hpos : 0 < a.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  · have hEq : a ∆ {i} = insert i a := by
      ext x
      by_cases hxi : x = i
      · subst hxi; simp [Finset.mem_symmDiff, hi]
      · simp [Finset.mem_symmDiff, hxi]
    rw [hEq, Finset.card_insert_of_notMem hi]

private lemma symmDiff_card_parity {n : ℕ} (a b : Finset (Fin n)) :
    (a ∆ b).card % 2 = (a.card + b.card) % 2 := by
  have h1 : (a ∆ b).card = (a \ b).card + (b \ a).card := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h2 : a.card = (a \ b).card + (a ∩ b).card := (Finset.card_sdiff_add_card_inter a b).symm
  have h3 : b.card = (b \ a).card + (a ∩ b).card := by
    rw [Finset.inter_comm]
    exact (Finset.card_sdiff_add_card_inter b a).symm
  omega

/-- An embedding of a subset `F` of `Q_n` into `ℕ` whose induced adjacency is consecutive integers. -/
private structure IsLinearEmbed {n : ℕ} (F : Finset (Finset (Fin n)))
    (idx : Finset (Fin n) → ℕ) : Prop where
  inj : Set.InjOn idx (F : Set (Finset (Fin n)))
  adj_iff : ∀ ⦃x y⦄, x ∈ F → y ∈ F →
    ((Hypercube n).Adj x y ↔ idx x + 1 = idx y ∨ idx y + 1 = idx x)

private lemma IsLinearEmbed.mono {n : ℕ} {H F : Finset (Finset (Fin n))}
    {idx : Finset (Fin n) → ℕ} (h : IsLinearEmbed F idx) (hHF : H ⊆ F) :
    IsLinearEmbed H idx where
  inj := h.inj.mono hHF
  adj_iff _ _ hx hy := h.adj_iff (hHF hx) (hHF hy)

private lemma IsLinearEmbed.deg_le_two {n : ℕ} {F : Finset (Finset (Fin n))}
    {idx : Finset (Fin n) → ℕ} (h : IsLinearEmbed F idx) {x : Finset (Fin n)} (hx : x ∈ F) :
    (F.filter (fun y => (Hypercube n).Adj x y)).card ≤ 2 := by
  have hinj : Set.InjOn idx ((F.filter (fun y => (Hypercube n).Adj x y)) : Set (Finset (Fin n))) :=
    h.inj.mono (Finset.filter_subset _ _)
  rw [← Finset.card_image_of_injOn hinj]
  have hsub : (F.filter (fun y => (Hypercube n).Adj x y)).image idx ⊆ {idx x + 1, idx x - 1} := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩
    rcases Finset.mem_filter.mp hy with ⟨hyF, hadj⟩
    rcases (h.adj_iff hx hyF).mp hadj with h1 | h2
    · simp [h1]
    · simp [show idx y = idx x - 1 by omega]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma IsLinearEmbed.not_three_nbrs {n : ℕ} {F : Finset (Finset (Fin n))}
    {idx : Finset (Fin n) → ℕ} (h : IsLinearEmbed F idx) {x y1 y2 y3 : Finset (Fin n)}
    (hx : x ∈ F) (h1 : y1 ∈ F) (h2 : y2 ∈ F) (h3 : y3 ∈ F)
    (ha1 : (Hypercube n).Adj x y1) (ha2 : (Hypercube n).Adj x y2) (ha3 : (Hypercube n).Adj x y3)
    (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3) : False := by
  have hsub : ({y1, y2, y3} : Finset _) ⊆ F.filter (fun y => (Hypercube n).Adj x y) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨h1, ha1⟩
    · exact Finset.mem_filter.mpr ⟨h2, ha2⟩
    · exact Finset.mem_filter.mpr ⟨h3, ha3⟩
  have hcard3 : ({y1, y2, y3} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hle := (Finset.card_le_card hsub).trans (h.deg_le_two hx)
  omega

/-- Directed edges inside `H` in `Hypercube n`. -/
private def dirEdges (n : ℕ) (H : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  (H ×ˢ H).filter (fun p => (Hypercube n).Adj p.1 p.2)

/-- Ascending edges inside `H` with respect to `idx`. -/
private def ascEdges {n : ℕ} (H : Finset (Finset (Fin n)))
    (idx : Finset (Fin n) → ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (H ×ˢ H).filter (fun p => idx p.1 + 1 = idx p.2)

private lemma card_dirEdges_eq_two_mul_ascEdges {n : ℕ} {H : Finset (Finset (Fin n))}
    {idx : Finset (Fin n) → ℕ} (h : IsLinearEmbed H idx) :
    (dirEdges n H).card = 2 * (ascEdges H idx).card := by
  let desc := (H ×ˢ H).filter (fun p => idx p.2 + 1 = idx p.1)
  have hunion : dirEdges n H = ascEdges H idx ∪ desc := by
    ext ⟨x, y⟩
    simp only [dirEdges, ascEdges, desc, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hx, hy⟩, hadj⟩
      rcases (h.adj_iff hx hy).mp hadj with h1 | h2
      · exact Or.inl ⟨⟨hx, hy⟩, h1⟩
      · exact Or.inr ⟨⟨hx, hy⟩, h2⟩
    · rintro (⟨⟨hx, hy⟩, h1⟩ | ⟨⟨hx, hy⟩, h2⟩)
      · exact ⟨⟨hx, hy⟩, (h.adj_iff hx hy).mpr (Or.inl h1)⟩
      · exact ⟨⟨hx, hy⟩, (h.adj_iff hx hy).mpr (Or.inr h2)⟩
  have hdisj : Disjoint (ascEdges H idx) desc := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [ascEdges, desc, Finset.mem_filter] at h1 h2
    omega
  have hdesc_eq : desc.card = (ascEdges H idx).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [desc, ascEdges, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro ⟨x, y⟩ hp
      simp only [ascEdges, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(y, x), by simp [desc, hp.1.1, hp.1.2, hp.2], rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hdesc_eq, two_mul]

private lemma card_ascEdges_le {n : ℕ} {H : Finset (Finset (Fin n))}
    {idx : Finset (Fin n) → ℕ} (h : IsLinearEmbed H idx) (hne : H.Nonempty) :
    (ascEdges H idx).card ≤ H.card - 1 := by
  have hne_im : (H.image idx).Nonempty := hne.image idx
  let m := (H.image idx).min' hne_im
  rcases Finset.mem_image.mp (Finset.min'_mem _ hne_im) with ⟨a0, ha0H, ha0m⟩
  have hmin : ∀ x ∈ H, m ≤ idx x := fun x hx =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem idx hx)
  have hinj : Set.InjOn Prod.snd (↑(ascEdges H idx) : Set (Finset (Fin n) × Finset (Fin n))) := by
    intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq
    simp only [Finset.mem_coe, ascEdges, Finset.mem_filter, Finset.mem_product] at hp1 hp2
    dsimp only at heq
    subst heq
    have hx : x1 = x2 := h.inj hp1.1.1 hp2.1.1 (by omega)
    subst hx; rfl
  have hsub : (ascEdges H idx).image Prod.snd ⊆ H.erase a0 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨x, y'⟩, hp, rfl⟩
    simp only [ascEdges, Finset.mem_filter, Finset.mem_product] at hp
    refine Finset.mem_erase.mpr ⟨?_, hp.1.2⟩
    rintro rfl
    have hle : idx y' ≤ idx x := by
      have h1 := hmin x hp.1.1
      dsimp only [m] at h1
      dsimp only at ha0m
      omega
    omega
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem ha0H])

private lemma hypercube_deg_eq (n : ℕ) (x : Finset (Fin n)) :
    (Finset.univ.filter (fun y : Finset (Fin n) => (Hypercube n).Adj x y)).card = n := by
  have hbij : (Finset.univ.filter (fun y : Finset (Fin n) => (Hypercube n).Adj x y)).card =
      (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_bij (fun y hy => (hypercube_adj_exists_flip (Finset.mem_filter.mp hy).2).choose)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro y1 hy1 y2 hy2 heq
      have h1 := (hypercube_adj_exists_flip (Finset.mem_filter.mp hy1).2).choose_spec
      have h2 := (hypercube_adj_exists_flip (Finset.mem_filter.mp hy2).2).choose_spec
      rw [h1, h2, heq]
    · intro i _
      refine ⟨x ∆ {i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hypercube_adj_flip x i⟩, ?_⟩
      have hspec := (hypercube_adj_exists_flip (hypercube_adj_flip x i)).choose_spec
      set j := (hypercube_adj_exists_flip (hypercube_adj_flip x i)).choose
      have hEq : ({i} : Finset (Fin n)) = {j} := by
        ext k
        have := Finset.ext_iff.mp hspec k
        simp only [Finset.mem_symmDiff, Finset.mem_singleton] at this ⊢
        tauto
      exact (Finset.singleton_injective hEq).symm
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Exact directed-edge balance identity in `Hypercube n`. -/
private lemma dirEdges_balance (n : ℕ) (H : Finset (Finset (Fin n))) :
    (dirEdges n H).card + n * (Finset.univ \ H).card =
    (dirEdges n (Finset.univ \ H)).card + n * H.card := by
  let Hc := Finset.univ \ H
  let cross1 := (H ×ˢ Hc).filter (fun p => (Hypercube n).Adj p.1 p.2)
  let cross2 := (Hc ×ˢ H).filter (fun p => (Hypercube n).Adj p.1 p.2)
  have hcross : cross1.card = cross2.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [cross1, cross2, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro ⟨x, y⟩ hp
      simp only [cross2, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(y, x), by simp [cross1, hp.1.1, hp.1.2, hp.2.symm], rfl⟩
  have hsum : ∀ (A : Finset (Finset (Fin n))),
      ((A ×ˢ (Finset.univ : Finset (Finset (Fin n)))).filter
        (fun p => (Hypercube n).Adj p.1 p.2)).card = n * A.card := by
    intro A
    let mkPair (x : Finset (Fin n)) : Finset (Fin n) ↪ Finset (Fin n) × Finset (Fin n) :=
      ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩
    have hEq : (A ×ˢ (Finset.univ : Finset (Finset (Fin n)))).filter
        (fun p => (Hypercube n).Adj p.1 p.2) =
        A.biUnion (fun x => (Finset.univ.filter (fun y => (Hypercube n).Adj x y)).map (mkPair x)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_biUnion, Finset.mem_map, mkPair]
      constructor
      · rintro ⟨hxA, hadj⟩
        exact ⟨x, hxA, y, ⟨trivial, hadj⟩, rfl⟩
      · rintro ⟨a, haA, b, ⟨-, hadj⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨haA, hadj⟩
    rw [hEq, Finset.card_biUnion]
    · simp only [Finset.card_map]
      calc ∑ x ∈ A, (Finset.univ.filter (fun y => (Hypercube n).Adj x y)).card
          = ∑ _x ∈ A, n := Finset.sum_congr rfl (fun x _ => hypercube_deg_eq n x)
        _ = n * A.card := by simp [mul_comm]
    · intro x1 _ x2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hpart1 : (dirEdges n H).card + cross1.card = n * H.card := by
    rw [← hsum H, ← Finset.card_union_of_disjoint]
    · congr 1
      ext ⟨x, y⟩
      simp only [dirEdges, cross1, Hc, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [dirEdges, cross1, Hc, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at h1 h2
      exact h2.1.2.2 h1.1.2
  have hpart2 : (dirEdges n (Finset.univ \ H)).card + cross2.card = n * (Finset.univ \ H).card := by
    change (dirEdges n Hc).card + cross2.card = n * Hc.card
    rw [← hsum Hc, ← Finset.card_union_of_disjoint]
    · congr 1
      ext ⟨x, y⟩
      simp only [dirEdges, cross2, Hc, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [dirEdges, cross2, Hc, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at h1 h2
      exact h1.1.2.2 h2.1.2
  omega

/-- Dimension 2 bound: any linearly-embedded subset of `Q_2` has at most 3 vertices. -/
private lemma card_le_three_of_dim_two {H : Finset (Finset (Fin 2))}
    {idx : Finset (Fin 2) → ℕ} (h : IsLinearEmbed H idx) : H.card ≤ 3 := by
  by_contra hgt
  push Not at hgt
  have hne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hle : H.card ≤ 4 := by
    calc H.card ≤ (Finset.univ : Finset (Finset (Fin 2))).card := Finset.card_le_univ H
      _ = 4 := by decide
  have hcard4 : H.card = 4 := by omega
  have hbal := dirEdges_balance 2 H
  have hc0 : (Finset.univ \ H).card = 0 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ H)]
    have hu : (Finset.univ : Finset (Finset (Fin 2))).card = 4 := by decide
    omega
  have hdir_le : (dirEdges 2 H).card ≤ 2 * (H.card - 1) := by
    rw [card_dirEdges_eq_two_mul_ascEdges h]
    exact Nat.mul_le_mul_left 2 (card_ascEdges_le h hne)
  omega

/-- Dimension 3 bound: any linearly-embedded subset of `Q_3` has at most 5 vertices. -/
private lemma card_le_five_of_dim_three {H : Finset (Finset (Fin 3))}
    {idx : Finset (Fin 3) → ℕ} (h : IsLinearEmbed H idx) : H.card ≤ 5 := by
  by_contra hgt
  push Not at hgt
  have hne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hbal := dirEdges_balance 3 H
  have hcomp : (Finset.univ \ H).card = 8 - H.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ H)]
    have hu : (Finset.univ : Finset (Finset (Fin 3))).card = 8 := by decide
    omega
  have hdir_le : (dirEdges 3 H).card ≤ 2 * (H.card - 1) := by
    rw [card_dirEdges_eq_two_mul_ascEdges h]
    exact Nat.mul_le_mul_left 2 (card_ascEdges_le h hne)
  have hle8 : H.card ≤ 8 := by
    calc H.card ≤ (Finset.univ : Finset (Finset (Fin 3))).card := Finset.card_le_univ H
      _ = 8 := by decide
  omega

/-- Structure of a 5-vertex linearly-embedded subset of `Q_3`: its `idx` values form 5 consecutive
integers `m, m+1, m+2, m+3, m+4`. -/
private lemma dim_three_card_five_structure {H : Finset (Finset (Fin 3))}
    {idx : Finset (Fin 3) → ℕ} (h : IsLinearEmbed H idx) (hcard : H.card = 5) :
    ∃ (m : ℕ) (a0 a1 a2 a3 a4 : Finset (Fin 3)),
      a0 ∈ H ∧ a1 ∈ H ∧ a2 ∈ H ∧ a3 ∈ H ∧ a4 ∈ H ∧
      idx a0 = m ∧ idx a1 = m + 1 ∧ idx a2 = m + 2 ∧ idx a3 = m + 3 ∧ idx a4 = m + 4 := by
  let Hc := Finset.univ \ H
  have hHc_card : Hc.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ H)]
    have hu : (Finset.univ : Finset (Finset (Fin 3))).card = 8 := by decide
    omega
  have hHc_edge : 2 ≤ (dirEdges 3 Hc).card := by
    suffices hex : ∃ u ∈ Hc, ∃ v ∈ Hc, (Hypercube 3).Adj u v by
      rcases hex with ⟨u, hu, v, hv, hadj⟩
      have hne_uv : (u, v) ≠ (v, u) := by
        intro heq
        exact (Hypercube 3).ne_of_adj hadj (Prod.mk.inj heq).1
      have hsub : ({(u, v), (v, u)} : Finset _) ⊆ dirEdges 3 Hc := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hadj⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hadj.symm⟩
      calc 2 = ({(u, v), (v, u)} : Finset _).card := (Finset.card_pair hne_uv).symm
        _ ≤ (dirEdges 3 Hc).card := Finset.card_le_card hsub
    by_contra hno
    push Not at hno
    let evens : Finset (Finset (Fin 3)) := Finset.univ.filter (fun s => s.card % 2 = 0)
    let odds : Finset (Finset (Fin 3)) := Finset.univ.filter (fun s => s.card % 2 = 1)
    have hev_card : evens.card = 4 := by decide
    have hod_card : odds.card = 4 := by decide
    let Ec := Hc ∩ evens
    let Oc := Hc ∩ odds
    have hsum_eo : Ec.card + Oc.card = 3 := by
      have hun : Ec ∪ Oc = Hc := by
        ext s
        simp only [Ec, Oc, evens, odds, Finset.mem_union, Finset.mem_inter,
          Finset.mem_filter, Finset.mem_univ, true_and]
        have := Nat.mod_two_eq_zero_or_one s.card
        tauto
      have hdisj : Disjoint Ec Oc := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [Ec, Oc, evens, odds, Finset.mem_inter, Finset.mem_filter] at hs1 hs2
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hun, hHc_card]
    have hcontra_mixed : ∀ (w : Finset (Fin 3)), w ∈ Hc →
        ∀ (P : Finset (Finset (Fin 3))), P.card = 4 →
        (∀ y, (Hypercube 3).Adj w y → y ∈ P) → (Hc ∩ P).card ≤ 1 := by
      intro w hw P hP hnbrs
      by_contra hgt
      push Not at hgt
      let N := Finset.univ.filter (fun y : Finset (Fin 3) => (Hypercube 3).Adj w y)
      have hN_card : N.card = 3 := hypercube_deg_eq 3 w
      have hN_sub : N ⊆ P := fun y hy => hnbrs y (Finset.mem_filter.mp hy).2
      have hdisj : Disjoint N (Hc ∩ P) := by
        rw [Finset.disjoint_left]
        intro y hyN hyH
        exact hno w hw y (Finset.mem_inter.mp hyH).1 (Finset.mem_filter.mp hyN).2
      have hun_sub : N ∪ (Hc ∩ P) ⊆ P := Finset.union_subset hN_sub Finset.inter_subset_right
      have := Finset.card_le_card hun_sub
      rw [Finset.card_union_of_disjoint hdisj, hN_card, hP] at this
      omega
    by_cases hE0 : Ec.card = 0
    · have hOc3 : Oc.card = 3 := by omega
      have hlt : Oc.card < odds.card := by omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨u, hu_odd, hu_notOc⟩
      have huH : u ∈ H := by
        by_contra hnu
        exact hu_notOc (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnu⟩, hu_odd⟩)
      have hall_ev_H : evens ⊆ H := by
        intro x hx
        by_contra hnx
        have : x ∈ Ec := Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnx⟩, hx⟩
        have := Finset.card_pos.mpr ⟨x, this⟩
        omega
      have hnbr_sub : Finset.univ.filter (fun y => (Hypercube 3).Adj u y) ⊆
          H.filter (fun y => (Hypercube 3).Adj u y) := by
        intro y hy
        have hadj := (Finset.mem_filter.mp hy).2
        have hpar := hypercube_adj_card_parity hadj
        have hu_par : u.card % 2 = 1 := (Finset.mem_filter.mp hu_odd).2
        have hy_ev : y ∈ evens := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        exact Finset.mem_filter.mpr ⟨hall_ev_H hy_ev, hadj⟩
      have hdeg := (Finset.card_le_card hnbr_sub).trans (h.deg_le_two huH)
      rw [hypercube_deg_eq 3 u] at hdeg
      omega
    · by_cases hO0 : Oc.card = 0
      · have hEc3 : Ec.card = 3 := by omega
        have hlt : Ec.card < evens.card := by omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨u, hu_ev, hu_notEc⟩
        have huH : u ∈ H := by
          by_contra hnu
          exact hu_notEc (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnu⟩, hu_ev⟩)
        have hall_od_H : odds ⊆ H := by
          intro x hx
          by_contra hnx
          have : x ∈ Oc := Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnx⟩, hx⟩
          have := Finset.card_pos.mpr ⟨x, this⟩
          omega
        have hnbr_sub : Finset.univ.filter (fun y => (Hypercube 3).Adj u y) ⊆
            H.filter (fun y => (Hypercube 3).Adj u y) := by
          intro y hy
          have hadj := (Finset.mem_filter.mp hy).2
          have hpar := hypercube_adj_card_parity hadj
          have hu_par : u.card % 2 = 0 := (Finset.mem_filter.mp hu_ev).2
          have hy_od : y ∈ odds := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          exact Finset.mem_filter.mpr ⟨hall_od_H hy_od, hadj⟩
        have hdeg := (Finset.card_le_card hnbr_sub).trans (h.deg_le_two huH)
        rw [hypercube_deg_eq 3 u] at hdeg
        omega
      · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hE0) with ⟨e, he⟩
        rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hO0) with ⟨o, ho⟩
        have hO_le1 : Oc.card ≤ 1 := hcontra_mixed e (Finset.mem_inter.mp he).1 odds hod_card (by
          intro y hadj
          have hpar := hypercube_adj_card_parity hadj
          have he_par : e.card % 2 = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        have hE_le1 : Ec.card ≤ 1 := hcontra_mixed o (Finset.mem_inter.mp ho).1 evens hev_card (by
          intro y hadj
          have hpar := hypercube_adj_card_parity hadj
          have ho_par : o.card % 2 = 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ho).2).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        omega
  have hne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hbal : (dirEdges 3 H).card + 3 * Hc.card = (dirEdges 3 Hc).card + 3 * H.card :=
    dirEdges_balance 3 H
  have hdir_eq := card_dirEdges_eq_two_mul_ascEdges h
  have hasc_le := card_ascEdges_le h hne
  have hasc4 : (ascEdges H idx).card = 4 := by omega
  have hne_im : (H.image idx).Nonempty := hne.image idx
  let m := (H.image idx).min' hne_im
  rcases Finset.mem_image.mp (Finset.min'_mem _ hne_im) with ⟨a0, ha0H, ha0m⟩
  have hmin : ∀ x ∈ H, m ≤ idx x := fun x hx =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem idx hx)
  have hpred : ∀ y ∈ H, idx y ≠ m → ∃ x ∈ H, idx x + 1 = idx y := by
    have hinj_snd : Set.InjOn Prod.snd (↑(ascEdges H idx) : Set (Finset (Fin 3) × Finset (Fin 3))) := by
      intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq
      simp only [Finset.mem_coe, ascEdges, Finset.mem_filter, Finset.mem_product] at hp1 hp2
      dsimp only at heq; subst heq
      have hx : x1 = x2 := h.inj hp1.1.1 hp2.1.1 (by omega)
      subst hx; rfl
    have hsub : (ascEdges H idx).image Prod.snd ⊆ H.erase a0 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨x, y'⟩, hp, rfl⟩
      simp only [ascEdges, Finset.mem_filter, Finset.mem_product] at hp
      refine Finset.mem_erase.mpr ⟨?_, hp.1.2⟩
      rintro rfl
      have hle : idx y' ≤ idx x := by
        have h1 := hmin x hp.1.1
        dsimp only [m] at h1
        dsimp only at ha0m
        omega
      omega
    have hcard_eq : ((ascEdges H idx).image Prod.snd).card = (H.erase a0).card := by
      rw [Finset.card_image_of_injOn hinj_snd, hasc4, Finset.card_erase_of_mem ha0H, hcard]
    have him_eq : (ascEdges H idx).image Prod.snd = H.erase a0 :=
      Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    intro y hy hne_m
    have hy_er : y ∈ H.erase a0 := Finset.mem_erase.mpr ⟨fun heq => hne_m (by rw [heq, ha0m]), hy⟩
    rw [← him_eq] at hy_er
    rcases Finset.mem_image.mp hy_er with ⟨⟨x, y'⟩, hp, rfl⟩
    simp only [ascEdges, Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨x, hp.1.1, hp.2⟩
  let M := (H.image idx).max' hne_im
  have hmax : ∀ x ∈ H, idx x ≤ M := fun x hx =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem idx hx)
  have hIcc_sub : Finset.Icc m M ⊆ H.image idx := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    suffices ∀ d, d ≤ M - m → M - d ∈ H.image idx by
      have := this (M - k) (by omega)
      rwa [show M - (M - k) = k by omega] at this
    intro d
    induction d with
    | zero =>
      intro _; simpa using Finset.max'_mem (H.image idx) hne_im
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      rcases Finset.mem_image.mp hprev with ⟨y, hyH, hy_eq⟩
      rcases hpred y hyH (by omega) with ⟨x, hxH, hx_eq⟩
      exact Finset.mem_image.mpr ⟨x, hxH, by omega⟩
  have hsub_Icc : H.image idx ⊆ Finset.Icc m M := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨x, hxH, rfl⟩
    exact Finset.mem_Icc.mpr ⟨hmin x hxH, hmax x hxH⟩
  have him_card : (H.image idx).card = 5 := by
    rw [Finset.card_image_of_injOn h.inj, hcard]
  have hM : M = m + 4 := by
    have hEq := Finset.Subset.antisymm hsub_Icc hIcc_sub
    have := congrArg Finset.card hEq
    rw [him_card, Nat.card_Icc] at this
    have hmM : m ≤ M := (hmin a0 ha0H).trans (hmax a0 ha0H)
    omega
  have hmem : ∀ j ≤ 4, ∃ a ∈ H, idx a = m + j := fun j hj => by
    have hk : m + j ∈ H.image idx := hIcc_sub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact Finset.mem_image.mp hk
  rcases hmem 1 (by omega) with ⟨a1, ha1H, ha1⟩
  rcases hmem 2 (by omega) with ⟨a2, ha2H, ha2⟩
  rcases hmem 3 (by omega) with ⟨a3, ha3H, ha3⟩
  rcases hmem 4 (by omega) with ⟨a4, ha4H, ha4⟩
  exact ⟨m, a0, a1, a2, a3, a4, ha0H, ha1H, ha2H, ha3H, ha4H, ha0m, ha1, ha2, ha3, ha4⟩

private def emb0 : Finset (Fin 3) ↪ Finset (Fin 4) :=
  ⟨fun s => s.map Fin.castSuccEmb, fun _ _ h => Finset.map_injective Fin.castSuccEmb h⟩

private def emb1 : Finset (Fin 3) ↪ Finset (Fin 4) :=
  ⟨fun s => insert 3 (s.map Fin.castSuccEmb), fun s1 s2 h => by
    apply Finset.map_injective Fin.castSuccEmb
    have h3_1 : (3 : Fin 4) ∉ s1.map Fin.castSuccEmb := by
      simp [Fin.ext_iff]; intro x _; omega
    have h3_2 : (3 : Fin 4) ∉ s2.map Fin.castSuccEmb := by
      simp [Fin.ext_iff]; intro x _; omega
    have := congrArg (fun t => t.erase 3) h
    simpa [Finset.erase_insert h3_1, Finset.erase_insert h3_2] using this⟩

private lemma emb0_apply (s : Finset (Fin 3)) : emb0 s = s.map Fin.castSuccEmb := rfl

private lemma emb1_apply (s : Finset (Fin 3)) : emb1 s = insert 3 (s.map Fin.castSuccEmb) := rfl

private lemma notMem_map_castSucc_three (s : Finset (Fin 3)) :
    (3 : Fin 4) ∉ s.map Fin.castSuccEmb := by
  simp [Fin.ext_iff]; intro x _; omega

private lemma emb0_ne_emb1 (s t : Finset (Fin 3)) : emb0 s ≠ emb1 t := by
  intro h
  have hmem : (3 : Fin 4) ∈ emb0 s := by rw [h, emb1_apply]; exact Finset.mem_insert_self _ _
  rw [emb0_apply] at hmem
  exact notMem_map_castSucc_three s hmem

private lemma emb0_adj_emb1 (s : Finset (Fin 3)) : (Hypercube 4).Adj (emb0 s) (emb1 s) := by
  rw [hypercube_adj_iff, emb0_apply, emb1_apply]
  have h3 := notMem_map_castSucc_three s
  have hEq : s.map Fin.castSuccEmb ∆ insert 3 (s.map Fin.castSuccEmb) = {3} := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hx3 : x = 3
    · subst hx3; simp [h3]
    · simp [hx3]
  rw [hEq, Finset.card_singleton]

private lemma emb0_adj_iff (s t : Finset (Fin 3)) :
    (Hypercube 4).Adj (emb0 s) (emb0 t) ↔ (Hypercube 3).Adj s t := by
  rw [hypercube_adj_iff, hypercube_adj_iff, emb0_apply, emb0_apply]
  have hEq : s.map Fin.castSuccEmb ∆ t.map Fin.castSuccEmb = (s ∆ t).map Fin.castSuccEmb := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_map]
    constructor
    · rintro (⟨⟨a, ha, rfl⟩, hnt⟩ | ⟨⟨a, ha, rfl⟩, hns⟩)
      · exact ⟨a, Or.inl ⟨ha, fun ht => hnt ⟨a, ht, rfl⟩⟩, rfl⟩
      · exact ⟨a, Or.inr ⟨ha, fun hs => hns ⟨a, hs, rfl⟩⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hnt⟩ | ⟨ha, hns⟩, rfl⟩
      · exact Or.inl ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ =>
          hnt (by rw [← Fin.castSuccEmb.injective hba]; exact hb)⟩
      · exact Or.inr ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ =>
          hns (by rw [← Fin.castSuccEmb.injective hba]; exact hb)⟩
  rw [hEq, Finset.card_map]

private lemma emb1_adj_iff (s t : Finset (Fin 3)) :
    (Hypercube 4).Adj (emb1 s) (emb1 t) ↔ (Hypercube 3).Adj s t := by
  rw [hypercube_adj_iff, hypercube_adj_iff, emb1_apply, emb1_apply]
  have h3s := notMem_map_castSucc_three s
  have h3t := notMem_map_castSucc_three t
  have hEq : insert 3 (s.map Fin.castSuccEmb) ∆ insert 3 (t.map Fin.castSuccEmb) =
      (s ∆ t).map Fin.castSuccEmb := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro (⟨rfl | ⟨a, ha, rfl⟩, hnt⟩ | ⟨rfl | ⟨a, ha, rfl⟩, hns⟩)
      · exact False.elim (hnt (Or.inl rfl))
      · exact ⟨a, Or.inl ⟨ha, fun ht => hnt (Or.inr ⟨a, ht, rfl⟩)⟩, rfl⟩
      · exact False.elim (hns (Or.inl rfl))
      · exact ⟨a, Or.inr ⟨ha, fun hs => hns (Or.inr ⟨a, hs, rfl⟩)⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hnt⟩ | ⟨ha, hns⟩, rfl⟩
      · refine Or.inl ⟨Or.inr ⟨a, ha, rfl⟩, ?_⟩
        rintro (h3 | ⟨b, hb, hba⟩)
        · exact h3s (Finset.mem_map.mpr ⟨a, ha, h3⟩)
        · exact hnt (by rw [← Fin.castSuccEmb.injective hba]; exact hb)
      · refine Or.inr ⟨Or.inr ⟨a, ha, rfl⟩, ?_⟩
        rintro (h3 | ⟨b, hb, hba⟩)
        · exact h3t (Finset.mem_map.mpr ⟨a, ha, h3⟩)
        · exact hns (by rw [← Fin.castSuccEmb.injective hba]; exact hb)
  rw [hEq, Finset.card_map]

/-- Helper for `Q_4`: impossible to have `F0.card = 5` and `F1.card = 4` in a linearly-embedded
subset `F` of `Q_4`. -/
private lemma dim_four_not_five_four {F : Finset (Finset (Fin 4))}
    {idx : Finset (Fin 4) → ℕ} (h : IsLinearEmbed F idx)
    (F0 F1 : Finset (Finset (Fin 3)))
    (hF0 : ∀ s, s ∈ F0 ↔ emb0 s ∈ F) (hF1 : ∀ s, s ∈ F1 ↔ emb1 s ∈ F)
    (h5 : F0.card = 5) (h4 : F1.card = 4) : False := by
  have hlin0 : IsLinearEmbed F0 (idx ∘ emb0) :=
    { inj := fun s1 hs1 s2 hs2 heq =>
        emb0.injective (h.inj ((hF0 s1).mp hs1) ((hF0 s2).mp hs2) heq)
      adj_iff := fun {s1 s2} hs1 hs2 => by
        rw [← emb0_adj_iff]
        exact h.adj_iff ((hF0 s1).mp hs1) ((hF0 s2).mp hs2) }
  rcases dim_three_card_five_structure hlin0 h5 with
    ⟨m, a0, a1, a2, a3, a4, ha0, ha1, ha2, ha3, ha4, hm0, hm1, hm2, hm3, hm4⟩
  dsimp only [Function.comp_apply] at hm0 hm1 hm2 hm3 hm4
  have ha1_not : a1 ∉ F1 := by
    intro hmem
    have hadj := emb0_adj_emb1 a1
    rcases (h.adj_iff ((hF0 a1).mp ha1) ((hF1 a1).mp hmem)).mp hadj with h1 | h2
    · exact emb0_ne_emb1 a2 a1 (h.inj ((hF0 a2).mp ha2) ((hF1 a1).mp hmem) (by omega))
    · exact emb0_ne_emb1 a0 a1 (h.inj ((hF0 a0).mp ha0) ((hF1 a1).mp hmem) (by omega))
  have ha2_not : a2 ∉ F1 := by
    intro hmem
    have hadj := emb0_adj_emb1 a2
    rcases (h.adj_iff ((hF0 a2).mp ha2) ((hF1 a2).mp hmem)).mp hadj with h1 | h2
    · exact emb0_ne_emb1 a3 a2 (h.inj ((hF0 a3).mp ha3) ((hF1 a2).mp hmem) (by omega))
    · exact emb0_ne_emb1 a1 a2 (h.inj ((hF0 a1).mp ha1) ((hF1 a2).mp hmem) (by omega))
  have ha3_not : a3 ∉ F1 := by
    intro hmem
    have hadj := emb0_adj_emb1 a3
    rcases (h.adj_iff ((hF0 a3).mp ha3) ((hF1 a3).mp hmem)).mp hadj with h1 | h2
    · exact emb0_ne_emb1 a4 a3 (h.inj ((hF0 a4).mp ha4) ((hF1 a3).mp hmem) (by omega))
    · exact emb0_ne_emb1 a2 a3 (h.inj ((hF0 a2).mp ha2) ((hF1 a3).mp hmem) (by omega))
  have h01 : (Hypercube 3).Adj a0 a1 := (hlin0.adj_iff ha0 ha1).mpr (Or.inl (by dsimp; omega))
  have h12 : (Hypercube 3).Adj a1 a2 := (hlin0.adj_iff ha1 ha2).mpr (Or.inl (by dsimp; omega))
  have h23 : (Hypercube 3).Adj a2 a3 := (hlin0.adj_iff ha2 ha3).mpr (Or.inl (by dsimp; omega))
  have h34 : (Hypercube 3).Adj a3 a4 := (hlin0.adj_iff ha3 ha4).mpr (Or.inl (by dsimp; omega))
  have hp01 := hypercube_adj_card_parity h01
  have hp12 := hypercube_adj_card_parity h12
  have hp23 := hypercube_adj_card_parity h23
  have hp34 := hypercube_adj_card_parity h34
  have hpar04 : (a0 ∆ a4).card % 2 = 0 := by
    rw [symmDiff_card_parity]; omega
  have hne04 : a0 ≠ a4 := fun heq => by rw [heq] at hm0; omega
  have hpos04 : 0 < (a0 ∆ a4).card := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
    intro hmt
    exact hne04 (symmDiff_eq_bot.mp hmt)
  have hle3 : (a0 ∆ a4).card ≤ 3 := by
    calc (a0 ∆ a4).card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
      _ = 3 := by decide
  have hcard2 : (a0 ∆ a4).card = 2 := by omega
  rcases Finset.card_eq_two.mp hcard2 with ⟨p, q, hpq, hpq_eq⟩
  let w1 := a0 ∆ {p}
  let w2 := a0 ∆ {q}
  have hw1_a0 : (Hypercube 3).Adj a0 w1 := hypercube_adj_flip a0 p
  have hw2_a0 : (Hypercube 3).Adj a0 w2 := hypercube_adj_flip a0 q
  have hw1_a4 : (Hypercube 3).Adj a4 w1 := by
    rw [hypercube_adj_iff]
    have hEq : a4 ∆ w1 = {q} := by
      ext x
      have hx := Finset.ext_iff.mp hpq_eq x
      simp only [w1, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      by_cases hxp : x = p
      · subst hxp; simp [hpq]; tauto
      · by_cases hxq : x = q
        · subst hxq; simp [hpq.symm]; tauto
        · simp [hxp, hxq] at hx ⊢; tauto
    rw [hEq, Finset.card_singleton]
  have hw2_a4 : (Hypercube 3).Adj a4 w2 := by
    rw [hypercube_adj_iff]
    have hEq : a4 ∆ w2 = {p} := by
      ext x
      have hx := Finset.ext_iff.mp hpq_eq x
      simp only [w2, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      by_cases hxp : x = p
      · subst hxp; simp [hpq]; tauto
      · by_cases hxq : x = q
        · subst hxq; simp [hpq.symm]; tauto
        · simp [hxp, hxq] at hx ⊢; tauto
    rw [hEq, Finset.card_singleton]
  have hw12 : w1 ≠ w2 := by
    intro heq
    have hxp := Finset.ext_iff.mp heq p
    simp only [w1, w2, Finset.mem_symmDiff, Finset.mem_singleton, hpq] at hxp
    tauto
  have hw_not_F0 : ∀ w, (Hypercube 3).Adj a0 w → (Hypercube 3).Adj a4 w → w ∉ F0 := by
    intro w hwa0 hwa4 hwF
    have h1 := (hlin0.adj_iff ha0 hwF).mp hwa0
    have h2 := (hlin0.adj_iff ha4 hwF).mp hwa4
    dsimp only [Function.comp_apply] at h1 h2
    omega
  have hw1_notF0 : w1 ∉ F0 := hw_not_F0 w1 hw1_a0 hw1_a4
  have hw2_notF0 : w2 ∉ F0 := hw_not_F0 w2 hw2_a0 hw2_a4
  have hpair_ne : a0 ≠ w1 ∧ a0 ≠ w2 ∧ a4 ≠ w1 ∧ a4 ≠ w2 :=
    ⟨fun heq => hw1_notF0 (heq ▸ ha0), fun heq => hw2_notF0 (heq ▸ ha0),
     fun heq => hw1_notF0 (heq ▸ ha4), fun heq => hw2_notF0 (heq ▸ ha4)⟩
  have hat_most_one : ∀ x y : Finset (Fin 3), x ≠ y →
      x ∈ ({a0, a4, w1, w2} : Finset _) → y ∈ ({a0, a4, w1, w2} : Finset _) →
      x ∈ F1 ∨ y ∈ F1 := by
    intro x y hxy hx hy
    by_contra hboth
    push Not at hboth
    have ha12 : a1 ≠ a2 := fun heq => by rw [heq] at hm1; omega
    have ha13 : a1 ≠ a3 := fun heq => by rw [heq] at hm1; omega
    have ha23 : a2 ≠ a3 := fun heq => by rw [heq] at hm2; omega
    have hdisj_xy : x ∉ ({a1, a2, a3} : Finset _) ∧ y ∉ ({a1, a2, a3} : Finset _) := by
      have hsub : ∀ z ∈ ({a0, a4, w1, w2} : Finset _), z ∉ ({a1, a2, a3} : Finset _) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · rintro (heq | heq | heq) <;> (rw [heq] at hm0; omega)
        · rintro (heq | heq | heq) <;> (rw [heq] at hm4; omega)
        · rintro (rfl | rfl | rfl) <;> exact hw1_notF0 (by assumption)
        · rintro (rfl | rfl | rfl) <;> exact hw2_notF0 (by assumption)
      exact ⟨hsub x hx, hsub y hy⟩
    have hdisj : Disjoint F1 ({a1, a2, a3, x, y} : Finset _) := by
      rw [Finset.disjoint_right]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ha1_not
      · exact ha2_not
      · exact ha3_not
      · exact hboth.1
      · exact hboth.2
    have h5card : ({a1, a2, a3, x, y} : Finset _).card = 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdisj_xy
      rw [Finset.card_insert_of_notMem (by simp [ha12, ha13, Ne.symm hdisj_xy.1.1, Ne.symm hdisj_xy.2.1]),
          Finset.card_insert_of_notMem (by simp [ha23, Ne.symm hdisj_xy.1.2.1, Ne.symm hdisj_xy.2.2.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hdisj_xy.1.2.2, Ne.symm hdisj_xy.2.2.2]),
          Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
    have htot : (F1 ∪ {a1, a2, a3, x, y}).card ≤ 8 := by
      calc (F1 ∪ {a1, a2, a3, x, y}).card
          ≤ (Finset.univ : Finset (Finset (Fin 3))).card := Finset.card_le_univ _
        _ = 8 := by decide
    rw [Finset.card_union_of_disjoint hdisj, h4, h5card] at htot
    omega
  by_cases ha0_1 : a0 ∈ F1
  · by_cases ha4_1 : a4 ∈ F1
    · have hw_mem : ∃ w ∈ F1, (Hypercube 3).Adj a0 w ∧ (Hypercube 3).Adj a4 w := by
        rcases hat_most_one w1 w2 hw12 (by simp) (by simp) with hw1 | hw2
        · exact ⟨w1, hw1, hw1_a0, hw1_a4⟩
        · exact ⟨w2, hw2, hw2_a0, hw2_a4⟩
      rcases hw_mem with ⟨w, hwF1, hwa0, hwa4⟩
      have hidx_a0 : idx (emb1 a0) + 1 = m := by
        rcases (h.adj_iff ((hF0 a0).mp ha0) ((hF1 a0).mp ha0_1)).mp (emb0_adj_emb1 a0) with h1 | h2
        · exfalso
          exact emb0_ne_emb1 a1 a0 (h.inj ((hF0 a1).mp ha1) ((hF1 a0).mp ha0_1) (by omega))
        · omega
      have hidx_a4 : idx (emb1 a4) = m + 5 := by
        rcases (h.adj_iff ((hF0 a4).mp ha4) ((hF1 a4).mp ha4_1)).mp (emb0_adj_emb1 a4) with h1 | h2
        · omega
        · exfalso
          exact emb0_ne_emb1 a3 a4 (h.inj ((hF0 a3).mp ha3) ((hF1 a4).mp ha4_1) (by omega))
      have hwa0' := (h.adj_iff ((hF1 a0).mp ha0_1) ((hF1 w).mp hwF1)).mp ((emb1_adj_iff a0 w).mpr hwa0)
      have hwa4' := (h.adj_iff ((hF1 a4).mp ha4_1) ((hF1 w).mp hwF1)).mp ((emb1_adj_iff a4 w).mpr hwa4)
      omega
    · have hw1 : w1 ∈ F1 := (hat_most_one a4 w1 hpair_ne.2.2.1 (by simp) (by simp)).resolve_left ha4_1
      have hw2 : w2 ∈ F1 := (hat_most_one a4 w2 hpair_ne.2.2.2 (by simp) (by simp)).resolve_left ha4_1
      exact h.not_three_nbrs ((hF1 a0).mp ha0_1) ((hF1 w1).mp hw1) ((hF1 w2).mp hw2) ((hF0 a0).mp ha0)
        ((emb1_adj_iff a0 w1).mpr hw1_a0) ((emb1_adj_iff a0 w2).mpr hw2_a0)
        (emb0_adj_emb1 a0).symm
        (fun heq => hw12 (emb1.injective heq)) (fun heq => emb0_ne_emb1 a0 w1 heq.symm)
        (fun heq => emb0_ne_emb1 a0 w2 heq.symm)
  · have ha4_1 : a4 ∈ F1 := (hat_most_one a0 a4 hne04 (by simp) (by simp)).resolve_left ha0_1
    have hw1 : w1 ∈ F1 := (hat_most_one a0 w1 hpair_ne.1 (by simp) (by simp)).resolve_left ha0_1
    have hw2 : w2 ∈ F1 := (hat_most_one a0 w2 hpair_ne.2.1 (by simp) (by simp)).resolve_left ha0_1
    exact h.not_three_nbrs ((hF1 a4).mp ha4_1) ((hF1 w1).mp hw1) ((hF1 w2).mp hw2) ((hF0 a4).mp ha4)
      ((emb1_adj_iff a4 w1).mpr hw1_a4) ((emb1_adj_iff a4 w2).mpr hw2_a4)
      (emb0_adj_emb1 a4).symm
      (fun heq => hw12 (emb1.injective heq)) (fun heq => emb0_ne_emb1 a4 w1 heq.symm)
      (fun heq => emb0_ne_emb1 a4 w2 heq.symm)

/-- Dimension 4 bound: any linearly-embedded subset of `Q_4` has at most 8 vertices. -/
private lemma card_le_eight_of_dim_four {F : Finset (Finset (Fin 4))}
    {idx : Finset (Fin 4) → ℕ} (h : IsLinearEmbed F idx) : F.card ≤ 8 := by
  by_contra hgt
  push Not at hgt
  rcases Finset.exists_subset_card_eq (by omega : 9 ≤ F.card) with ⟨F', hF'sub, hF'card⟩
  have h' : IsLinearEmbed F' idx := h.mono hF'sub
  let F0 : Finset (Finset (Fin 3)) := Finset.univ.filter (fun s => emb0 s ∈ F')
  let F1 : Finset (Finset (Fin 3)) := Finset.univ.filter (fun s => emb1 s ∈ F')
  have hF0_mem : ∀ s, s ∈ F0 ↔ emb0 s ∈ F' := fun s => by simp [F0]
  have hF1_mem : ∀ s, s ∈ F1 ↔ emb1 s ∈ F' := fun s => by simp [F1]
  have hpart : F' = F0.map emb0 ∪ F1.map emb1 := by
    ext v
    simp only [Finset.mem_union, Finset.mem_map, hF0_mem, hF1_mem]
    constructor
    · intro hv
      let proj : Finset (Fin 3) := Finset.univ.filter (fun i => i.castSucc ∈ v)
      have hproj_map : proj.map Fin.castSuccEmb = v.erase 3 := by
        ext x
        simp only [proj, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSuccEmb_apply, Finset.mem_erase]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨by intro heq; have := congrArg Fin.val heq; simp at this; omega, hi⟩
        · rintro ⟨hx3, hxv⟩
          have hxlt : x.val < 3 := by
            have := x.isLt
            have : x.val ≠ 3 := fun h3 => hx3 (Fin.ext h3)
            omega
          exact ⟨⟨x.val, hxlt⟩, by convert hxv; exact Fin.ext rfl, Fin.ext rfl⟩
      by_cases h3 : (3 : Fin 4) ∈ v
      · right
        have hEq : emb1 proj = v := by
          rw [emb1_apply, hproj_map, Finset.insert_erase h3]
        exact ⟨proj, hEq.symm ▸ hv, hEq⟩
      · left
        have hEq : emb0 proj = v := by
          rw [emb0_apply, hproj_map, Finset.erase_eq_of_notMem h3]
        exact ⟨proj, hEq.symm ▸ hv, hEq⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) <;> exact hs
  have hdisj : Disjoint (F0.map emb0) (F1.map emb1) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_map.mp hv1 with ⟨s, _, rfl⟩
    rcases Finset.mem_map.mp hv2 with ⟨t, _, heq⟩
    exact emb0_ne_emb1 s t heq.symm
  have hsum : F0.card + F1.card = 9 := by
    have := congrArg Finset.card hpart
    rw [hF'card, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at this
    exact this.symm
  have hlin0 : IsLinearEmbed F0 (idx ∘ emb0) :=
    { inj := fun s1 hs1 s2 hs2 heq =>
        emb0.injective (h'.inj ((hF0_mem s1).mp hs1) ((hF0_mem s2).mp hs2) heq)
      adj_iff := fun {s1 s2} hs1 hs2 => by
        rw [← emb0_adj_iff]
        exact h'.adj_iff ((hF0_mem s1).mp hs1) ((hF0_mem s2).mp hs2) }
  have hlin1 : IsLinearEmbed F1 (idx ∘ emb1) :=
    { inj := fun s1 hs1 s2 hs2 heq =>
        emb1.injective (h'.inj ((hF1_mem s1).mp hs1) ((hF1_mem s2).mp hs2) heq)
      adj_iff := fun {s1 s2} hs1 hs2 => by
        rw [← emb1_adj_iff]
        exact h'.adj_iff ((hF1_mem s1).mp hs1) ((hF1_mem s2).mp hs2) }
  have h0_le : F0.card ≤ 5 := card_le_five_of_dim_three hlin0
  have h1_le : F1.card ≤ 5 := card_le_five_of_dim_three hlin1
  by_cases h54 : F0.card = 5
  · exact dim_four_not_five_four h' F0 F1 hF0_mem hF1_mem h54 (by omega)
  · let flip3 : Finset (Fin 4) ≃ Finset (Fin 4) :=
      { toFun := fun v => v ∆ {3}
        invFun := fun v => v ∆ {3}
        left_inv := fun v => by ext x; simp
        right_inv := fun v => by ext x; simp }
    have hflip_invol : ∀ v, flip3 (flip3 v) = v := fun v => flip3.left_inv v
    have hflip_adj : ∀ u v, (Hypercube 4).Adj (flip3 u) (flip3 v) ↔ (Hypercube 4).Adj u v := by
      intro u v
      simp only [hypercube_adj_iff, flip3, Equiv.coe_fn_mk]
      have : (u ∆ {3}) ∆ (v ∆ {3}) = u ∆ v := by
        ext x; simp [Finset.mem_symmDiff]; tauto
      rw [this]
    have hflip_emb0 : ∀ s, flip3 (emb0 s) = emb1 s := fun s => by
      rw [emb0_apply, emb1_apply]
      change s.map Fin.castSuccEmb ∆ {3} = insert 3 (s.map Fin.castSuccEmb)
      have h3 := notMem_map_castSucc_three s
      ext x
      by_cases hx3 : x = 3
      · subst hx3; simp [Finset.mem_symmDiff, h3]
      · simp [Finset.mem_symmDiff, hx3]
    have hflip_emb1 : ∀ s, flip3 (emb1 s) = emb0 s := fun s => by
      rw [← hflip_emb0 s, hflip_invol]
    let F'' := F'.map flip3.toEmbedding
    have h'' : IsLinearEmbed F'' (idx ∘ flip3) :=
      { inj := fun u hu v hv heq => by
          rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
          rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
          simp only [Function.comp_apply, Equiv.toEmbedding_apply, hflip_invol] at heq ⊢
          rw [h'.inj hu' hv' heq]
        adj_iff := fun {u v} hu hv => by
          rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
          rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
          simp only [Function.comp_apply, Equiv.toEmbedding_apply, hflip_adj, hflip_invol]
          exact h'.adj_iff hu' hv' }
    have hF1_mem' : ∀ s, s ∈ F1 ↔ emb0 s ∈ F'' := fun s => by
      rw [hF1_mem]
      simp only [F'', Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hs; exact ⟨emb1 s, hs, hflip_emb1 s⟩
      · rintro ⟨v, hv, hveq⟩
        have : v = emb1 s := by rw [← hflip_invol v, hveq, hflip_emb0]
        rwa [← this]
    have hF0_mem' : ∀ s, s ∈ F0 ↔ emb1 s ∈ F'' := fun s => by
      rw [hF0_mem]
      simp only [F'', Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hs; exact ⟨emb0 s, hs, hflip_emb0 s⟩
      · rintro ⟨v, hv, hveq⟩
        have : v = emb0 s := by rw [← hflip_invol v, hveq, hflip_emb1]
        rwa [← this]
    exact dim_four_not_five_four h'' F1 F0 hF1_mem' hF0_mem' (by omega) (by omega)

/-- General dimension `n ≥ 4`: decompose `Q_n` into `2^(n - 4)` disjoint 4-cubes. -/
private lemma card_le_pow_of_four_le {n : ℕ} (hn : 4 ≤ n)
    {F : Finset (Finset (Fin n))} {idx : Finset (Fin n) → ℕ} (h : IsLinearEmbed F idx) :
    F.card ≤ 2 ^ (n - 1) := by
  let head : Finset (Fin n) → Finset (Fin 4) := fun v =>
    Finset.univ.filter (fun i : Fin 4 => ⟨i.val, by omega⟩ ∈ v)
  let tail : Finset (Fin n) → Finset (Fin (n - 4)) := fun v =>
    Finset.univ.filter (fun j : Fin (n - 4) => ⟨j.val + 4, by omega⟩ ∈ v)
  have hfiber : ∀ t : Finset (Fin (n - 4)), (F.filter (fun v => tail v = t)).card ≤ 8 := by
    intro t
    let Ft := F.filter (fun v => tail v = t)
    have hhead_inj : Set.InjOn head (Ft : Set (Finset (Fin n))) := by
      intro u hu v hv heq
      have htu := (Finset.mem_filter.mp hu).2
      have htv := (Finset.mem_filter.mp hv).2
      ext x
      have hx_lt : x.val < n := x.isLt
      by_cases hx : x.val < 4
      · have h1 := Finset.ext_iff.mp heq ⟨x.val, hx⟩
        simpa [head] using h1
      · have hx' : x.val - 4 < n - 4 := by omega
        have h1 := Finset.ext_iff.mp (htu.trans htv.symm) ⟨x.val - 4, hx'⟩
        have hx_eq : (⟨x.val - 4 + 4, by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
        simpa [tail, hx_eq] using h1
    have hhead_adj : ∀ u ∈ Ft, ∀ v ∈ Ft,
        (Hypercube 4).Adj (head u) (head v) ↔ (Hypercube n).Adj u v := by
      intro u hu v hv
      have htu := (Finset.mem_filter.mp hu).2
      have htv := (Finset.mem_filter.mp hv).2
      simp only [hypercube_adj_iff]
      have hcard_eq : (head u ∆ head v).card = (u ∆ v).card := by
        refine Finset.card_bij (fun (i : Fin 4) _ => (⟨i.val, by omega⟩ : Fin n)) ?_ ?_ ?_
        · intro i hi
          simpa [head, Finset.mem_symmDiff] using hi
        · intro i1 _ i2 _ heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro x hx
          have hx_lt : x.val < n := x.isLt
          have hxlt : x.val < 4 := by
            by_contra hge
            have hx' : x.val - 4 < n - 4 := by omega
            have h1 := Finset.ext_iff.mp (htu.trans htv.symm) ⟨x.val - 4, hx'⟩
            have hx_eq : (⟨x.val - 4 + 4, by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
            simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, hx_eq] at h1
            simp only [Finset.mem_symmDiff] at hx
            tauto
          refine ⟨⟨x.val, hxlt⟩, ?_, Fin.ext rfl⟩
          simpa [head, Finset.mem_symmDiff] using hx
      rw [hcard_eq]
    let idx4 : Finset (Fin 4) → ℕ := fun s => idx (Function.invFunOn head (Ft : Set _) s)
    have hlin4 : IsLinearEmbed (Ft.image head) idx4 :=
      { inj := fun s1 hs1 s2 hs2 heq => by
          rcases Finset.mem_image.mp hs1 with ⟨u1, hu1, rfl⟩
          rcases Finset.mem_image.mp hs2 with ⟨u2, hu2, rfl⟩
          have hu1' : Function.invFunOn head (Ft : Set _) (head u1) = u1 :=
            hhead_inj (Function.invFunOn_mem ⟨u1, hu1, rfl⟩) hu1
              (Function.invFunOn_eq ⟨u1, hu1, rfl⟩)
          have hu2' : Function.invFunOn head (Ft : Set _) (head u2) = u2 :=
            hhead_inj (Function.invFunOn_mem ⟨u2, hu2, rfl⟩) hu2
              (Function.invFunOn_eq ⟨u2, hu2, rfl⟩)
          simp only [idx4, hu1', hu2'] at heq
          rw [h.inj (Finset.mem_filter.mp hu1).1 (Finset.mem_filter.mp hu2).1 heq]
        adj_iff := fun {s1 s2} hs1 hs2 => by
          rcases Finset.mem_image.mp hs1 with ⟨u1, hu1, rfl⟩
          rcases Finset.mem_image.mp hs2 with ⟨u2, hu2, rfl⟩
          have hu1' : Function.invFunOn head (Ft : Set _) (head u1) = u1 :=
            hhead_inj (Function.invFunOn_mem ⟨u1, hu1, rfl⟩) hu1
              (Function.invFunOn_eq ⟨u1, hu1, rfl⟩)
          have hu2' : Function.invFunOn head (Ft : Set _) (head u2) = u2 :=
            hhead_inj (Function.invFunOn_mem ⟨u2, hu2, rfl⟩) hu2
              (Function.invFunOn_eq ⟨u2, hu2, rfl⟩)
          simp only [idx4, hu1', hu2']
          rw [hhead_adj u1 hu1 u2 hu2]
          exact h.adj_iff (Finset.mem_filter.mp hu1).1 (Finset.mem_filter.mp hu2).1 }
    rw [← Finset.card_image_of_injOn hhead_inj]
    exact card_le_eight_of_dim_four hlin4
  calc F.card
      = ∑ t : Finset (Fin (n - 4)), (F.filter (fun v => tail v = t)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext v
          simp
        · intro t1 _ t2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
    _ ≤ ∑ _t : Finset (Fin (n - 4)), 8 := Finset.sum_le_sum (fun t _ => hfiber t)
    _ = Fintype.card (Finset (Fin (n - 4))) * 8 := by simp
    _ = 2 ^ (n - 4) * 2 ^ 3 := by rw [Fintype.card_finset, Fintype.card_fin]; rfl
    _ = 2 ^ (n - 1) := by rw [← pow_add]; congr 1; omega

/-- Unified bound: for every `n ≥ 1`, any linearly-embedded subset `F` of `Q_n` has
`F.card ≤ 2 ^ (n - 1) + 1`. -/
private lemma linearEmbed_card_le : ∀ (n : ℕ), 1 ≤ n →
    ∀ (F : Finset (Finset (Fin n))) (idx : Finset (Fin n) → ℕ),
      IsLinearEmbed F idx → F.card ≤ 2 ^ (n - 1) + 1
  | 0, hn, _, _, _ => by omega
  | 1, _, F, _, _ => by
    have hle : F.card ≤ 2 := by
      calc F.card ≤ (Finset.univ : Finset (Finset (Fin 1))).card := Finset.card_le_univ F
        _ = 2 := by decide
    omega
  | 2, _, F, _, h => by
    have := card_le_three_of_dim_two h
    omega
  | 3, _, F, _, h => by
    have := card_le_five_of_dim_three h
    omega
  | n + 4, _, F, _, h => by
    have := card_le_pow_of_four_le (by omega : 4 ≤ n + 4) h
    omega

/-- Helper: extract consecutive adjacency from `P.support`. -/
private lemma walk_support_adj_succ {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) (i : ℕ) (hi : i + 1 < P.support.length) :
    G.Adj P.support[i] P.support[i + 1] := by
  induction P generalizing i with
  | nil => simp at hi
  | @cons a b c hadj Q ih =>
    cases i with
    | zero =>
      simpa [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.head_support] using hadj
    | succ i =>
      exact ih i (by simpa [SimpleGraph.Walk.support_cons] using hi)

/-- Helper: if `s(x, y) ∈ P.edges` and `P.support.Nodup`, then their `idxOf` differ by 1. -/
private lemma walk_mem_edges_idxOf {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) (hnodup : P.support.Nodup) {x y : V} (he : s(x, y) ∈ P.edges) :
    P.support.idxOf x + 1 = P.support.idxOf y ∨ P.support.idxOf y + 1 = P.support.idxOf x := by
  induction P with
  | nil => simp at he
  | @cons a b c hadj Q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    simp only [SimpleGraph.Walk.support_cons] at hnodup ⊢
    rcases List.nodup_cons.mp hnodup with ⟨ha_notQ, hQ_nodup⟩
    have hidx_b : Q.support.idxOf b = 0 := by
      cases Q with
      | nil => simp
      | cons _ _ => simp
    have hba : b ≠ a := fun h => ha_notQ (h ▸ Q.start_mem_support)
    rcases he with he | he
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · subst hx; subst hy
        left
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hba.symm, hidx_b]
      · subst hx; subst hy
        right
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hba.symm, hidx_b]
    · have hxQ : x ∈ Q.support := Q.fst_mem_support_of_mem_edges he
      have hyQ : y ∈ Q.support := Q.snd_mem_support_of_mem_edges he
      have hxa : a ≠ x := fun h => ha_notQ (h ▸ hxQ)
      have hya : a ≠ y := fun h => ha_notQ (h ▸ hyQ)
      rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hya]
      rcases ih hQ_nodup he with h1 | h2
      · left; omega
      · right; omega

/-- Every snake of length `k` in `Hypercube n` (`n ≥ 1`) satisfies `k ≤ 2 ^ (n - 1)`. -/
private lemma snake_length_le (n : ℕ) (hn : 1 ≤ n) (S : Subgraph (Hypercube n)) (k : ℕ)
    (hS : IsSnakeInGraphOfLength (Hypercube n) S k) : k ≤ 2 ^ (n - 1) := by
  rcases hS with ⟨hInd, u, v, P, hPath, rfl, rfl⟩
  let F : Finset (Finset (Fin n)) := P.support.toFinset
  let idx : Finset (Fin n) → ℕ := fun x => P.support.idxOf x
  have hnodup : P.support.Nodup := hPath.support_nodup
  have hF_card : F.card = P.length + 1 := by
    rw [List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_support]
  have hlin : IsLinearEmbed F idx :=
    { inj := fun x hx y hy heq => by
        have hx' : x ∈ P.support := List.mem_toFinset.mp hx
        have hy' : y ∈ P.support := List.mem_toFinset.mp hy
        have hlt_x : idx x < P.support.length := List.idxOf_lt_length_of_mem hx'
        have hlt_y : idx y < P.support.length := List.idxOf_lt_length_of_mem hy'
        calc x = P.support[idx x]'hlt_x := (List.getElem_idxOf hlt_x).symm
          _ = P.support[idx y]'hlt_y := by congr 1
          _ = y := List.getElem_idxOf hlt_y
      adj_iff := fun {x y} hx hy => by
        have hx' : x ∈ P.support := List.mem_toFinset.mp hx
        have hy' : y ∈ P.support := List.mem_toFinset.mp hy
        constructor
        · intro hadj
          have hxV : x ∈ P.toSubgraph.verts := P.mem_verts_toSubgraph.mpr hx'
          have hyV : y ∈ P.toSubgraph.verts := P.mem_verts_toSubgraph.mpr hy'
          have hsub_adj : P.toSubgraph.Adj x y := hInd hxV hyV hadj
          have he : s(x, y) ∈ P.edges := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hsub_adj
          exact walk_mem_edges_idxOf P hnodup he
        · rintro (h1 | h2)
          · have hlt : idx x + 1 < P.support.length := by
              rw [h1]; exact List.idxOf_lt_length_of_mem hy'
            have hadj := walk_support_adj_succ P (idx x) hlt
            have hx_eq : P.support[idx x]'(by omega) = x := List.getElem_idxOf _
            have hy_eq : P.support[idx x + 1]'hlt = y := by
              convert List.getElem_idxOf (List.idxOf_lt_length_of_mem hy')
            rwa [hx_eq, hy_eq] at hadj
          · have hlt : idx y + 1 < P.support.length := by
              rw [h2]; exact List.idxOf_lt_length_of_mem hx'
            have hadj := walk_support_adj_succ P (idx y) hlt
            have hy_eq : P.support[idx y]'(by omega) = y := List.getElem_idxOf _
            have hx_eq : P.support[idx y + 1]'hlt = x := by
              convert List.getElem_idxOf (List.idxOf_lt_length_of_mem hx')
            rw [hy_eq, hx_eq] at hadj
            exact hadj.symm }
  have hle := linearEmbed_card_le n hn F idx hlin
  omega

end Proof

/--
For $n \geq 1$, an upper bound on the length of the longest snake in a box is $2^{n-1}$
(see [DK67, Theorem B]).
-/
public theorem snake_upper_bound (n : ℕ) (hn : 1 ≤ n) : LongestSnakeInTheBox n ≤ 2 ^ (n - 1) := by
  unfold LongestSnakeInTheBox LongestSnakeInGraph
  apply csSup_le'
  rintro k ⟨S, hS⟩
  exact snake_length_le n hn S k hS

end SnakeInBox
