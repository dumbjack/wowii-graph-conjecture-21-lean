/-
Copyright 2026 Hong Haomiao (洪浩淼).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of vertices of maximum eccentricity. -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture21

open SimpleGraph

private def counterAdjBool (u v : Fin 10) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 4 || b == 7 || b == 9)) ||
  (a == 1 && (b == 5 || b == 8)) ||
  (a == 2 && (b == 6 || b == 8)) ||
  (a == 3 && b == 7) ||
  (a == 4 && (b == 7 || b == 9)) ||
  (a == 5 && b == 8) ||
  (a == 6 && b == 9) ||
  (a == 7 && b == 9)

private def counterGraph : SimpleGraph (Fin 10) where
  Adj u v := counterAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel counterGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (counterAdjBool u v = true))

private def distMat (u v : Fin 10) : ℕ :=
  let row : List ℕ :=
    match u.val with
    | 0 => [0, 5, 3, 2, 1, 5, 2, 1, 4, 1]
    | 1 => [5, 0, 2, 6, 5, 1, 3, 5, 1, 4]
    | 2 => [3, 2, 0, 4, 3, 2, 1, 3, 1, 2]
    | 3 => [2, 6, 4, 0, 2, 6, 3, 1, 5, 2]
    | 4 => [1, 5, 3, 2, 0, 5, 2, 1, 4, 1]
    | 5 => [5, 1, 2, 6, 5, 0, 3, 5, 1, 4]
    | 6 => [2, 3, 1, 3, 2, 3, 0, 2, 2, 1]
    | 7 => [1, 5, 3, 1, 1, 5, 2, 0, 4, 1]
    | 8 => [4, 1, 1, 5, 4, 1, 2, 4, 0, 3]
    | _ => [1, 4, 2, 2, 1, 4, 1, 1, 3, 0]
  row.getD v.val 0

private lemma distMat_self (u : Fin 10) : distMat u u = 0 := by
  fin_cases u <;> rfl

private lemma distMat_lip (u v w : Fin 10) (h : counterGraph.Adj u v) :
    distMat u w ≤ distMat v w + 1 := by
  revert h
  fin_cases u <;> fin_cases v <;> fin_cases w <;> decide

private lemma distMat_zero_eq (u v : Fin 10) (h : distMat u v = 0) : u = v := by
  revert h
  fin_cases u <;> fin_cases v <;> decide

private lemma distMat_step (u v : Fin 10) (h : 0 < distMat u v) :
    ∃ w : Fin 10, counterGraph.Adj u w ∧ distMat w v + 1 = distMat u v := by
  revert h
  fin_cases u <;> fin_cases v <;> decide

private lemma distMat_le_walk_length :
    ∀ {u v : Fin 10} (p : counterGraph.Walk u v), distMat u v ≤ p.length
  | u, _, .nil => by rw [distMat_self]; exact Nat.zero_le _
  | u, v, @Walk.cons _ _ _ w _ hadj q => by
    have ih := distMat_le_walk_length q
    have hlip := distMat_lip u w v hadj
    simp only [Walk.length_cons]
    omega

private lemma exists_walk_of_distMat :
    ∀ (k : ℕ) (u v : Fin 10), distMat u v = k →
      ∃ p : counterGraph.Walk u v, p.length = k
  | 0, u, v, h => by
    obtain rfl := distMat_zero_eq u v h
    exact ⟨.nil, rfl⟩
  | k + 1, u, v, h => by
    obtain ⟨w, hadj, hw⟩ := distMat_step u v (by omega)
    obtain ⟨q, hq⟩ := exists_walk_of_distMat k w v (by omega)
    exact ⟨.cons hadj q, by simp [hq]⟩

private lemma counterGraph_connected : counterGraph.Connected := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, _⟩ := exists_walk_of_distMat (distMat u v) u v rfl
  exact ⟨p⟩

private lemma dist_eq_distMat (u v : Fin 10) : counterGraph.dist u v = distMat u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_of_distMat (distMat u v) u v rfl
    exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := counterGraph_connected.exists_walk_length_eq_dist u v
    exact hp ▸ distMat_le_walk_length p

private lemma edist_eq_distMat (u v : Fin 10) : counterGraph.edist u v = (distMat u v : ℕ∞) := by
  rw [← (counterGraph_connected.preconnected u v).coe_dist_eq_edist, dist_eq_distMat]

private lemma eccent_eq (u : Fin 10) :
    counterGraph.eccent u = ((Finset.univ.sup (distMat u) : ℕ) : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro v
    rw [edist_eq_distMat]
    exact_mod_cast Finset.le_sup (f := distMat u) (Finset.mem_univ v)
  · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 10))
      Finset.univ_nonempty (distMat u)
    rw [hv, ← edist_eq_distMat]
    exact SimpleGraph.edist_le_eccent

private lemma ediam_eq : counterGraph.ediam = (6 : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.ediam_le_iff]
    intro u v
    rw [edist_eq_distMat]
    have hle : distMat u v ≤ 6 := by
      fin_cases u <;> fin_cases v <;> decide
    exact_mod_cast hle
  · have h6 : counterGraph.edist 1 3 = (6 : ℕ∞) := by
      rw [edist_eq_distMat]; rfl
    rw [← h6]
    exact SimpleGraph.edist_le_ediam

private lemma mem_maxEccentricityVertices_iff (v : Fin 10) :
    v ∈ counterGraph.maxEccentricityVertices ↔ Finset.univ.sup (distMat v) = 6 := by
  unfold SimpleGraph.maxEccentricityVertices
  simp only [Set.mem_ofPred_eq, eccent_eq, ediam_eq]
  exact_mod_cast Iff.rfl

private lemma card_inter_clique_le_two (s K : Finset (Fin 10))
    (hs : (counterGraph.induce s).IsBipartite)
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → counterGraph.Adj u v) :
    (s ∩ K).card ≤ 2 := by
  rcases hs with ⟨c⟩
  have hinj : Set.InjOn (fun v : Fin 10 => if hv : v ∈ s then c ⟨v, hv⟩ else 0)
      ((s ∩ K : Finset (Fin 10)) : Set (Fin 10)) := by
    intro u hu v hv heq
    have hu' := Finset.mem_inter.mp hu
    have hv' := Finset.mem_inter.mp hv
    simp only [dite_eq_left hu'.1, dite_eq_left hv'.1] at heq
    by_contra hne
    exact c.valid (show (counterGraph.induce s).Adj ⟨u, hu'.1⟩ ⟨v, hv'.1⟩ from
      hK u hu'.2 v hv'.2 hne) heq
  have hcard := Finset.card_le_card_of_injOn
    (fun v : Fin 10 => if hv : v ∈ s then c ⟨v, hv⟩ else 0)
    (fun _ _ => Finset.mem_univ _) hinj
  simpa using hcard

private lemma card_le_seven_of_bipartite (s : Finset (Fin 10))
    (hs : (counterGraph.induce s).IsBipartite) : s.card ≤ 7 := by
  let K1 : Finset (Fin 10) := {0, 4, 7, 9}
  let K2 : Finset (Fin 10) := {1, 5, 8}
  let R : Finset (Fin 10) := {2, 3, 6}
  have hcover : s ⊆ (s ∩ K1) ∪ (s ∩ K2) ∪ R := by
    intro v hv
    have hv' : v ∈ K1 ∨ v ∈ K2 ∨ v ∈ R := by
      fin_cases v <;> decide
    rcases hv' with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, h⟩))
    · exact Finset.mem_union_right _ h
  have hK1 : (s ∩ K1).card ≤ 2 := card_inter_clique_le_two s K1 hs (by decide)
  have hK2 : (s ∩ K2).card ≤ 2 := card_inter_clique_le_two s K2 hs (by decide)
  have hR : R.card = 3 := by decide
  calc s.card
      ≤ ((s ∩ K1) ∪ (s ∩ K2) ∪ R).card := Finset.card_le_card hcover
    _ ≤ ((s ∩ K1) ∪ (s ∩ K2)).card + R.card := Finset.card_union_le _ _
    _ ≤ (s ∩ K1).card + (s ∩ K2).card + R.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 2 + 2 + 3 := by omega
    _ = 7 := rfl

private lemma largestInducedBipartite_le_seven :
    counterGraph.largestInducedBipartiteSubgraphSize ≤ 7 := by
  unfold SimpleGraph.largestInducedBipartiteSubgraphSize
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    exact ⟨Coloring.mk (fun v => False.elim (by simpa using v.prop))
      (fun {u} => False.elim (by simpa using u.prop))⟩
  · rintro n ⟨s, hs, rfl⟩
    exact card_le_seven_of_bipartite s hs

open scoped Classical in
/--
WOWII Conjecture 21 claims that for a simple connected graph $G$,
$$b(G) \ge \left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $B$ is the periphery (the
vertices of largest eccentricity) and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the
positive distances $d(b, v)$ over ordered pairs with $b \in B$.

The claim is false.
-/
theorem conjecture21 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * avgB⌉ ≤ (G.largestInducedBipartiteSubgraphSize : ℤ) := by
  intro hall
  have hbound := hall (Fin 10) counterGraph counterGraph_connected
  dsimp only at hbound
  have hB : (Finset.univ.filter fun v : Fin 10 => v ∈ counterGraph.maxEccentricityVertices) =
      {1, 3, 5} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_maxEccentricityVertices_iff]
    fin_cases v <;> decide
  have hPB_eq :
      (((Finset.univ.filter fun v : Fin 10 => v ∈ counterGraph.maxEccentricityVertices) ×ˢ
        Finset.univ).filter fun p => 0 < counterGraph.dist p.1 p.2) =
      ((({1, 3, 5} : Finset (Fin 10)) ×ˢ Finset.univ).filter fun p =>
        0 < distMat p.1 p.2) := by
    rw [hB]
    ext p
    simp [dist_eq_distMat]
  rw [hPB_eq] at hbound
  have hsum_nat :
      (∑ p ∈ ((({1, 3, 5} : Finset (Fin 10)) ×ˢ Finset.univ).filter fun p =>
        0 < distMat p.1 p.2), counterGraph.dist p.1 p.2) = 95 := by
    have hcongr :
        (∑ p ∈ ((({1, 3, 5} : Finset (Fin 10)) ×ˢ Finset.univ).filter fun p =>
          0 < distMat p.1 p.2), counterGraph.dist p.1 p.2) =
        (∑ p ∈ ((({1, 3, 5} : Finset (Fin 10)) ×ˢ Finset.univ).filter fun p =>
          0 < distMat p.1 p.2), distMat p.1 p.2) :=
      Finset.sum_congr rfl fun p _ => dist_eq_distMat p.1 p.2
    rw [hcongr]
    decide
  have hsum_real :
      (∑ p ∈ ((({1, 3, 5} : Finset (Fin 10)) ×ˢ Finset.univ).filter fun p =>
        0 < distMat p.1 p.2), (counterGraph.dist p.1 p.2 : ℝ)) = 95 := by
    rw [← Nat.cast_sum, hsum_nat]
    norm_num
  have hcard :
      (((({1, 3, 5} : Finset (Fin 10)) ×ˢ Finset.univ).filter fun p =>
        0 < distMat p.1 p.2).card) = 27 := by
    decide
  rw [hsum_real, hcard] at hbound
  have hgt7 : (7 : ℝ) < 2 * ((95 : ℝ) / (27 : ℕ)) := by norm_num
  have hceil : (8 : ℤ) ≤ ⌈2 * ((95 : ℝ) / (27 : ℕ))⌉ := by
    have h7lt : (7 : ℤ) < ⌈2 * ((95 : ℝ) / (27 : ℕ))⌉ :=
      Int.lt_ceil.mpr (by exact_mod_cast hgt7)
    omega
  have hb : (counterGraph.largestInducedBipartiteSubgraphSize : ℤ) ≤ 7 := by
    exact_mod_cast largestInducedBipartite_le_seven
  omega

end WrittenOnTheWallII.GraphConjecture21
