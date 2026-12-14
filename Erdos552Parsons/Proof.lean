import Erdos552Parsons.Statement
import Erdos552Parsons.Friendship
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# Parsons' theorems on `R(C₄, K_{1,n})`

`Erdos552Parsons.parsons`:
1. `R(C₄, K_{1,n}) ≤ n + ⌈√n⌉ + 1` for `n ≥ 2`;
2. `R(C₄, K_{1,q²}) = q² + q + 1` for prime powers `q`.

Upper bound (`upper`): a `C₄`-free graph on `N = n + s + 1` vertices (`s = ⌈√n⌉`) whose complement
has no `K_{1,n}` has minimum degree `≥ s + 1`. Double counting paths of length two
(`regular_friendship`) forces `n = s²`, regularity of degree `s + 1 ≥ 3` and exactly one common
neighbour for every pair, which the friendship theorem (regular case, `Friendship.lean`) excludes.

Lower bound (`lower`): the polarity graph of the projective plane over `F = GF(q)` for the form
`x₀y₂ + x₁y₁ + x₂y₀`, with the absolute point `(0:0:1)` removed, in affine coordinates
(`polGraph` on `F × F ⊕ F`): `q² + q` vertices, `C₄`-free, minimum degree `≥ q`.
-/

namespace Erdos552Parsons

open SimpleGraph Finset

/-- Two distinct vertices have at most one common neighbour. -/
def UCN {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y w w', x ≠ y → G.Adj x w → G.Adj y w → G.Adj x w' → G.Adj y w' → w = w'

lemma c4_adj_cases : ∀ a b : Fin 4, (cycleGraph 4).Adj a b →
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) := by
  decide

lemma c4_free_of_ucn {V : Type*} {G : SimpleGraph V} (h : UCN G) :
    ¬ (cycleGraph 4).IsContained G := by
  rintro ⟨f⟩
  have h01 : G.Adj (f.toHom 0) (f.toHom 1) := f.toHom.map_adj (by decide)
  have h21 : G.Adj (f.toHom 2) (f.toHom 1) := f.toHom.map_adj (by decide)
  have h03 : G.Adj (f.toHom 0) (f.toHom 3) := f.toHom.map_adj (by decide)
  have h23 : G.Adj (f.toHom 2) (f.toHom 3) := f.toHom.map_adj (by decide)
  have h02 : f.toHom 0 ≠ f.toHom 2 := fun e => absurd (f.injective e) (by decide)
  exact absurd (f.injective (h _ _ _ _ h02 h01 h21 h03 h23)) (by decide)

lemma ucn_of_c4_free {V : Type*} {G : SimpleGraph V} (h : ¬ (cycleGraph 4).IsContained G) :
    UCN G := by
  intro x y w w' hxy hxw hyw hxw' hyw'
  by_contra hww
  apply h
  refine ⟨⟨⟨![x, w, y, w'], ?_⟩, ?_⟩⟩
  · intro a b hab
    rcases c4_adj_cases a b hab with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h
    · exact hxw
    · exact hxw.symm
    · exact hyw.symm
    · exact hyw
    · exact hyw'
    · exact hyw'.symm
    · exact hxw'.symm
    · exact hxw'
  · have e1 := hxw.ne
    have e2 := hxw'.ne
    have e3 := hyw.ne
    have e4 := hyw'.ne
    intro a b
    fin_cases a <;> fin_cases b <;> simp <;> tauto

lemma star_le_degree {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj] {n : ℕ}
    (h : (completeBipartiteGraph (Fin 1) (Fin n)).IsContained H) : ∃ v, n ≤ H.degree v := by
  obtain ⟨f⟩ := h
  refine ⟨f.toHom (Sum.inl 0), ?_⟩
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin n)))
    (t := H.neighborFinset (f.toHom (Sum.inl 0))) (fun i => f.toHom (Sum.inr i))
    (by
      intro i _
      simp only [coe_neighborFinset, mem_neighborSet]
      exact f.toHom.map_adj (by simp [completeBipartiteGraph]))
    (by
      intro i _ j _ hij
      exact Sum.inr_injective (f.injective hij))
  simpa using this

lemma star_of_le_degree {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj] {n : ℕ}
    (v : V) (h : n ≤ H.degree v) : (completeBipartiteGraph (Fin 1) (Fin n)).IsContained H := by
  have hc : Fintype.card (Fin n) ≤ Fintype.card (H.neighborSet v) := by
    rw [Fintype.card_fin, card_neighborSet_eq_degree]; exact h
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  have hg : ∀ i, H.Adj v (g i) := fun i => (g i).2
  refine ⟨⟨⟨Sum.elim (fun _ => v) (fun i => (g i : V)), ?_⟩, ?_⟩⟩
  · rintro (a | a) (b | b) hab <;> simp [completeBipartiteGraph] at hab ⊢
    · exact hg b
    · exact (hg a).symm
  · rintro (a | a) (b | b) hab
    · rw [Subsingleton.elim a b]
    · exact absurd hab (hg b).ne
    · exact absurd hab (hg a).ne.symm
    · rw [g.injective (Subtype.ext hab)]

/-- Double counting of paths of length two. -/
lemma regular_friendship {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k) (hucn : UCN G) (hdeg : ∀ v, k ≤ G.degree v)
    (hcard : Fintype.card V - 1 ≤ k * (k - 1)) :
    (∀ v, G.degree v = k) ∧ ∀ a b, a ≠ b → ∃ w, G.Adj a w ∧ G.Adj b w := by
  let r : V → V × V → Prop := fun v p => G.Adj v p.1 ∧ G.Adj v p.2
  have dc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset V)) (t := (univ : Finset V).offDiag) r
  have hA : ∀ v, #(bipartiteAbove r (univ : Finset V).offDiag v)
      = G.degree v * (G.degree v - 1) := by
    intro v
    have : bipartiteAbove r (univ : Finset V).offDiag v = (G.neighborFinset v).offDiag := by
      ext ⟨a, b⟩
      simp only [bipartiteAbove, mem_filter, mem_offDiag, mem_univ, true_and, r,
        mem_neighborFinset]
      tauto
    rw [this, Finset.offDiag_card, Nat.mul_sub_one, card_neighborFinset_eq_degree]
  have hB : ∀ p ∈ (univ : Finset V).offDiag, #(bipartiteBelow r (univ : Finset V) p) ≤ 1 := by
    rintro ⟨a, b⟩ hp
    rw [Finset.card_le_one]
    intro w hw w' hw'
    simp only [bipartiteBelow, mem_filter, mem_univ, true_and, r, mem_offDiag] at hw hw' hp
    exact hucn a b w w' hp hw.1.symm hw.2.symm hw'.1.symm hw'.2.symm
  have h1 : ∑ _v : V, k * (k - 1) ≤ ∑ v : V, G.degree v * (G.degree v - 1) :=
    Finset.sum_le_sum fun v _ => Nat.mul_le_mul (hdeg v) (Nat.sub_le_sub_right (hdeg v) 1)
  have h2 : ∑ p ∈ (univ : Finset V).offDiag, #(bipartiteBelow r (univ : Finset V) p)
      ≤ ∑ _p ∈ (univ : Finset V).offDiag, 1 := Finset.sum_le_sum hB
  have hoff : ∑ _p ∈ (univ : Finset V).offDiag, 1
      = Fintype.card V * (Fintype.card V - 1) := by
    rw [← Finset.card_eq_sum_ones, Finset.offDiag_card, Nat.mul_sub_one, Finset.card_univ]
  have hconst : ∑ _v : V, k * (k - 1) = Fintype.card V * (k * (k - 1)) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hdc : ∑ v : V, G.degree v * (G.degree v - 1)
      = ∑ p ∈ (univ : Finset V).offDiag, #(bipartiteBelow r (univ : Finset V) p) := by
    rw [← dc]; exact Finset.sum_congr rfl fun v _ => (hA v).symm
  have h3 : Fintype.card V * (Fintype.card V - 1) ≤ Fintype.card V * (k * (k - 1)) :=
    Nat.mul_le_mul_left _ hcard
  have eq1 : ∑ _v : V, k * (k - 1) = ∑ v : V, G.degree v * (G.degree v - 1) := by omega
  have eq2 : ∑ p ∈ (univ : Finset V).offDiag, #(bipartiteBelow r (univ : Finset V) p)
      = ∑ _p ∈ (univ : Finset V).offDiag, 1 := by omega
  constructor
  · intro v
    have hv := (Finset.sum_eq_sum_iff_of_le (fun v _ =>
      Nat.mul_le_mul (hdeg v) (Nat.sub_le_sub_right (hdeg v) 1))).1 eq1 v (mem_univ v)
    by_contra hne
    have hlt : k + 1 ≤ G.degree v := by have := hdeg v; omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h5 : (j + 1 + 1) * (j + 1) ≤ G.degree v * (G.degree v - 1) :=
      Nat.mul_le_mul hlt (by omega)
    simp only [Nat.add_sub_cancel] at hv
    nlinarith
  · intro a b hab
    have hp := (Finset.sum_eq_sum_iff_of_le hB).1 eq2 (a, b) (by simp [hab])
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (by rw [hp]; exact one_pos)
    simp only [bipartiteBelow, mem_filter, mem_univ, true_and, r] at hw
    exact ⟨w, hw.1.symm, hw.2.symm⟩

theorem upper (n : ℕ) (hn : 2 ≤ n) :
    n + ⌈Real.sqrt n⌉₊ + 1 ∈ {N : ℕ | ∀ C : SimpleGraph (Fin N),
      (cycleGraph 4).IsContained C ∨ (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Cᶜ} := by
  classical
  intro C
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h4, hstar⟩ := hcon
  have hucn := ucn_of_c4_free h4
  generalize hs : ⌈Real.sqrt n⌉₊ = s at C h4 hstar hucn
  have hns : n ≤ s * s := by
    have h := Nat.le_ceil (Real.sqrt n)
    rw [hs] at h
    have : (n : ℝ) ≤ (s : ℝ) * s := by
      calc (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
        _ ≤ s * s := mul_le_mul h h (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast this
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have : s * s ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hdeg : ∀ v, s + 1 ≤ C.degree v := by
    intro v
    by_contra hlt
    apply hstar
    apply star_of_le_degree v
    rw [degree_compl, Fintype.card_fin]
    omega
  have hcard : Fintype.card (Fin (n + s + 1)) - 1 ≤ (s + 1) * (s + 1 - 1) := by
    rw [Fintype.card_fin]
    simp only [Nat.add_sub_cancel]
    nlinarith
  obtain ⟨hreg, hfr⟩ := regular_friendship C (s + 1) (by omega) hucn hdeg hcard
  have : Nonempty (Fin (n + s + 1)) := ⟨⟨0, by omega⟩⟩
  refine FriendshipExcerpt.regular_friendship_false C (d := s + 1) ?_ hreg (by omega)
  intro v w hvw
  obtain ⟨u, hu⟩ := hfr v w hvw
  exact ⟨u, hu, fun u' hu' => hucn v w u' u hvw hu'.1 hu'.2 hu.1 hu.2⟩

section Lower

variable {F : Type*} [Field F]

/-- Orthogonality for `x₀y₂ + x₁y₁ + x₂y₀` on the points `(1:a:b)` (`inl (a, b)`) and
`(0:1:-c)` (`inr c`). -/
def polRel : (F × F) ⊕ F → (F × F) ⊕ F → Prop
  | .inl (a, b), .inl (c, d) => b + d + a * c = 0
  | .inl (a, _), .inr c => a = c
  | .inr c, .inl (a, _) => a = c
  | .inr _, .inr _ => False

variable (F) in
/-- The polarity graph minus one absolute point. -/
def polGraph : SimpleGraph ((F × F) ⊕ F) := SimpleGraph.fromRel polRel

lemma adj_ll (a b c d : F) : (polGraph F).Adj (.inl (a, b)) (.inl (c, d)) ↔
    (a, b) ≠ (c, d) ∧ b + d + a * c = 0 := by
  have : d + b + c * a = b + d + a * c := by ring
  simp [polGraph, polRel, this]

lemma adj_lr (a b c : F) : (polGraph F).Adj (.inl (a, b)) (.inr c) ↔ a = c := by
  simp [polGraph, polRel]

lemma adj_rl (a b c : F) : (polGraph F).Adj (.inr c) (.inl (a, b)) ↔ a = c := by
  simp [polGraph, polRel]

lemma adj_rr (c c' : F) : ¬ (polGraph F).Adj (.inr c) (.inr c') := by
  simp [polGraph, polRel]

lemma pol_ucn : UCN (polGraph F) := by
  intro x y w w' hxy h1 h2 h3 h4
  rcases x with ⟨a, b⟩ | c <;> rcases y with ⟨a', b'⟩ | c' <;> rcases w with ⟨e, f⟩ | g <;>
    rcases w' with ⟨e', f'⟩ | g' <;>
    simp only [adj_ll, adj_lr, adj_rl, adj_rr] at h1 h2 h3 h4
  · -- inl inl inl inl
    have key : (a - a') * (e - e') = 0 := by linear_combination h1.2 - h2.2 - h3.2 + h4.2
    rcases mul_eq_zero.1 key with h | h
    · have haa : a = a' := sub_eq_zero.1 h
      subst haa
      exact absurd (by rw [show b = b' by linear_combination h1.2 - h2.2]) hxy
    · have hee : e = e' := sub_eq_zero.1 h
      subst hee
      rw [show f = f' by linear_combination h1.2 - h3.2]
  · -- inl inl inl inr
    obtain rfl := h3
    obtain rfl := h4
    exact absurd (by rw [show b = b' by linear_combination h1.2 - h2.2]) hxy
  · obtain rfl := h1
    obtain rfl := h2
    exact absurd (by rw [show b = b' by linear_combination h3.2 - h4.2]) hxy
  · rw [← h1, h3]
  · obtain rfl := h2
    obtain rfl := h4
    rw [show f = f' by linear_combination h1.2 - h3.2]
  · obtain rfl := h1
    obtain rfl := h3
    rw [show f = f' by linear_combination h2.2 - h4.2]
  · exact absurd (by rw [← h1, h2]) hxy

lemma pol_degree [Fintype F] [DecidableEq F] [DecidableRel (polGraph F).Adj]
    (v : (F × F) ⊕ F) : Fintype.card F ≤ (polGraph F).degree v := by
  rw [← Finset.card_univ (α := F), ← card_neighborFinset_eq_degree]
  rcases v with ⟨a, b⟩ | c
  · apply Finset.card_le_card_of_injOn
      (fun c => if c = a then (Sum.inr a : (F × F) ⊕ F) else Sum.inl (c, -b - a * c))
    · intro c _
      simp only [coe_neighborFinset, mem_neighborSet]
      split_ifs with h
      · rw [adj_lr]
      · rw [adj_ll]
        exact ⟨fun h' => h (congrArg Prod.fst h').symm, by ring⟩
    · intro c _ c' _ h
      dsimp only at h
      split_ifs at h with h1 h2 h2
      · rw [h1, h2]
      · exact congrArg Prod.fst (Sum.inl.inj h)
  · apply Finset.card_le_card_of_injOn (fun b => (Sum.inl (c, b) : (F × F) ⊕ F))
    · intro b _
      simp only [coe_neighborFinset, mem_neighborSet]
      rw [adj_rl]
    · intro b _ b' _ h
      exact congrArg Prod.snd (Sum.inl.inj h)

end Lower

/-- Restricting a good graph to `N` of its vertices. -/
lemma exists_of_graph {V : Type*} [Fintype V] (G : SimpleGraph V) (n N : ℕ)
    (hN : N ≤ Fintype.card V) (h4 : UCN G)
    (hstar : ¬ (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Gᶜ) :
    ∃ C : SimpleGraph (Fin N), ¬ (cycleGraph 4).IsContained C ∧
      ¬ (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Cᶜ := by
  obtain ⟨e⟩ : Nonempty (Fin N ↪ V) := Function.Embedding.nonempty_of_card_le (by simpa using hN)
  refine ⟨G.comap e, ?_, ?_⟩
  · apply c4_free_of_ucn
    intro x y w w' hxy h1 h2 h3 h4'
    exact e.injective (h4 _ _ _ _ (e.injective.ne hxy) h1 h2 h3 h4')
  · intro hc
    apply hstar
    refine hc.trans ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
    intro a b hab
    simp only [compl_adj, comap_adj] at hab ⊢
    exact ⟨e.injective.ne hab.1, hab.2⟩

theorem lower (q : ℕ) (hq : IsPrimePow q) (N : ℕ) (hN : N ≤ q ^ 2 + q) :
    ∃ C : SimpleGraph (Fin N), ¬ (cycleGraph 4).IsContained C ∧
      ¬ (completeBipartiteGraph (Fin 1) (Fin (q ^ 2))).IsContained Cᶜ := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp.nat_prime⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcardF : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  have hpos : 0 < p ^ k := Nat.pos_of_ne_zero (pow_ne_zero _ hp.nat_prime.ne_zero)
  have hcardV : Fintype.card ((GaloisField p k × GaloisField p k) ⊕ GaloisField p k)
      = (p ^ k) ^ 2 + p ^ k := by
    rw [Fintype.card_sum, Fintype.card_prod, hcardF, sq]
  refine exists_of_graph (polGraph (GaloisField p k)) _ N (by rw [hcardV]; exact hN) pol_ucn ?_
  intro hc
  obtain ⟨v, hv⟩ := star_le_degree hc
  have hd := pol_degree (F := GaloisField p k) v
  rw [degree_compl, hcardV] at hv
  rw [hcardF] at hd
  have := pow_pos hpos 2
  omega

theorem parsons : statement := by
  constructor
  · intro n hn
    exact Nat.sInf_le (upper n hn)
  · intro q hq
    have h2 : 2 ≤ q := hq.two_le
    have hceil : ⌈Real.sqrt ((q ^ 2 : ℕ) : ℝ)⌉₊ = q := by
      rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg q), Nat.ceil_natCast]
    have hmem := upper (q ^ 2) (by nlinarith)
    rw [hceil] at hmem
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨_, hmem⟩
    intro m hm
    by_contra hlt
    obtain ⟨C, hC4, hCs⟩ := lower q hq m (by omega)
    rcases hm C with h | h
    · exact hC4 h
    · exact hCs h

end Erdos552Parsons
