import Base
import AP8Bridge
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic
set_option warningAsError true
namespace Erdos650

noncomputable def q0 (x : ℝ) (a : ℕ) : ℕ := ⌊x / (a : ℝ)⌋₊ + 1
noncomputable def q (N : ℕ) (x : ℝ) (a : ℕ) : ℕ :=
  if 2*a ≤ N ∧ q0 x a % 2 = 0 then q0 x a + 1 else q0 x a
noncomputable def z (N : ℕ) (x : ℝ) (a : ℕ) : ℕ := a * q N x a
noncomputable def points (N : ℕ) (x : ℝ) (a : ℕ) : Finset ℕ :=
  if a < N then {z N x a, z N x a + a, z N x a + 2*a}
  else {z N x a, z N x a + a}

noncomputable def neighbors (N : ℕ) (x : ℝ) (a : ℕ) : Finset ℕ :=
  (Finset.range ⌈x+3*(N : ℝ)⌉₊).filter (fun b =>
    (b : ℝ) ∈ Set.Ioo x (x+3*(N : ℝ)) ∧ a ∣ b)

theorem mem_neighbors {N a b : ℕ} {x : ℝ} :
    b ∈ neighbors N x a ↔
      (b : ℝ) ∈ Set.Ioo x (x+3*(N : ℝ)) ∧ a ∣ b := by
  classical
  simp only [neighbors, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.1.2,h⟩

theorem q0_bounds {x : ℝ} {a : ℕ} (hx : 0 ≤ x) (ha : 0 < a) :
    x < (a : ℝ)*(q0 x a : ℝ) ∧
      (a : ℝ)*(q0 x a : ℝ) ≤ x + a := by
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  have hdiv : 0 ≤ x/(a:ℝ) := div_nonneg hx haR.le
  have hf := Nat.floor_le hdiv
  have ht := Nat.lt_floor_add_one (x/(a:ℝ))
  have h1 := (le_div_iff₀ haR).mp hf
  have h2 := (div_lt_iff₀ haR).mp ht
  simp only [q0, Nat.cast_add, Nat.cast_one]
  constructor <;> nlinarith

theorem q_bounds {N a : ℕ} {x : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    x < (z N x a : ℝ) ∧
      (z N x a : ℝ) ≤ x + 2*(a:ℝ) ∧
      (¬ 2*a ≤ N → (z N x a : ℝ) ≤ x+a) := by
  obtain ⟨hlo,hhi⟩ := q0_bounds hx ha
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  unfold z q
  split
  · rename_i h
    push_cast
    refine ⟨by nlinarith,by nlinarith,?_⟩
    exact fun hn => False.elim (hn h.1)
  · push_cast
    exact ⟨hlo,by linarith,fun _ => hhi⟩

theorem odd_q {N a : ℕ} {x : ℝ} (h : 2*a ≤ N) :
    q N x a % 2 = 1 := by
  unfold q
  split <;> omega

theorem no_twice_dvd {N a : ℕ} {x : ℝ}
    (ha : 0 < a) (h : 2*a ≤ N) : ¬ 2*a ∣ z N x a := by
  intro hd
  unfold z at hd
  rw [Nat.mul_comm 2 a, Nat.mul_dvd_mul_iff_left ha] at hd
  have hm := Nat.mod_eq_zero_of_dvd hd
  have ho := odd_q (x := x) h
  omega

theorem points_subset {N a : ℕ} {x : ℝ}
    (hx : 1 ≤ x) (ha : 0 < a) (han : a ≤ N) :
    points N x a ⊆ neighbors N x a := by
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  have hnR : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hlo,hhi,hs⟩ := q_bounds (N := N) (by linarith : 0 ≤ x) ha
  have hd : a ∣ z N x a := ⟨q N x a,rfl⟩
  have haN : (a:ℝ) ≤ N := by exact_mod_cast han
  have h0 : (z N x a : ℝ) < x+3*(N:ℝ) := by linarith
  have h1 : ((z N x a + a : ℕ) : ℝ) < x+3*(N:ℝ) := by
    push_cast
    by_cases h : 2*a ≤ N
    · have hh : 2*(a:ℝ) ≤ N := by exact_mod_cast h
      linarith
    · linarith [hs h]
  have h2 : a < N → ((z N x a + 2*a : ℕ) : ℝ) < x+3*(N:ℝ) := by
    intro h
    have hh : (a:ℝ) < N := by exact_mod_cast h
    push_cast
    by_cases ht : 2*a ≤ N
    · have htr : 2*(a:ℝ) ≤ N := by exact_mod_cast ht
      linarith
    · linarith [hs ht]
  intro b hb
  rw [mem_neighbors]
  unfold points at hb
  split at hb
  · rename_i h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨⟨hlo,h0⟩,hd⟩
    · exact ⟨⟨by push_cast; linarith,h1⟩,dvd_add hd (dvd_refl _)⟩
    · exact ⟨⟨by push_cast; linarith,h2 h⟩,dvd_add hd (dvd_mul_left _ _)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact ⟨⟨hlo,h0⟩,hd⟩
    · exact ⟨⟨by push_cast; linarith,h1⟩,dvd_add hd (dvd_refl _)⟩

theorem points_card {N a : ℕ} {x : ℝ} (ha : 0 < a) :
    (points N x a).card = if a < N then 3 else 2 := by
  unfold points
  split
  · have h1 : z N x a ≠ z N x a + a := by omega
    have h2 : z N x a ≠ z N x a + 2*a := by omega
    have h3 : z N x a+a ≠ z N x a+2*a := by omega
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1,h2⟩), Finset.card_insert_of_notMem (by simpa using h3), Finset.card_singleton]
  · have h1 : z N x a ≠ z N x a + a := by omega
    rw [Finset.card_insert_of_notMem (by simpa using h1), Finset.card_singleton]

theorem gap_shape {N a u v : ℕ} {x : ℝ} (ha : 0 < a)
    (huv : u < v) (hu : u ∈ points N x a) (hv : v ∈ points N x a) :
    v-u = a ∨ (v-u = 2*a ∧ u = z N x a) := by
  unfold points at hu hv
  split at hu
  · rename_i h
    simp [h, Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> rcases hv with h | h | h <;> omega
  · rename_i h
    simp [h, Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> rcases hv with h | h <;> omega

theorem edge_unique_ordered {N a b u v : ℕ} {x : ℝ}
    (hx : 1 ≤ x) (ha : 0 < a) (hb : 0 < b) (han : a ≤ N) (hbn : b ≤ N)
    (huv : u < v)
    (hua : u ∈ points N x a) (hva : v ∈ points N x a)
    (hub : u ∈ points N x b) (hvb : v ∈ points N x b) : a = b := by
  have ga := gap_shape ha huv hua hva
  have gb := gap_shape hb huv hub hvb
  rcases ga with ga | ⟨ga,hza⟩ <;> rcases gb with gb | ⟨gb,hzb⟩
  · omega
  · have he : a = 2*b := by omega
    have hd := (mem_neighbors.mp (points_subset hx ha han hua)).2
    rw [he,hzb] at hd
    exact False.elim (no_twice_dvd hb (by omega) hd)
  · have he : b = 2*a := by omega
    have hd := (mem_neighbors.mp (points_subset hx hb hbn hub)).2
    rw [he,hza] at hd
    exact False.elim (no_twice_dvd ha (by omega) hd)
  · omega

theorem edge_unique {N a b u v : ℕ} {x : ℝ}
    (hx : 1 ≤ x) (ha : 0 < a) (hb : 0 < b) (han : a ≤ N) (hbn : b ≤ N)
    (hne : u ≠ v)
    (hua : u ∈ points N x a) (hva : v ∈ points N x a)
    (hub : u ∈ points N x b) (hvb : v ∈ points N x b) : a = b := by
  by_cases h : u < v
  · exact edge_unique_ordered hx ha hb han hbn h hua hva hub hvb
  · exact edge_unique_ordered hx ha hb han hbn (by omega) hva hua hvb hub

theorem actual_pair_bound (N : ℕ) (x : ℝ) (A : Finset ℕ)
    (hx : 1 ≤ x) (hA : A ⊆ Finset.Icc 1 N) :
    6*A.card ≤ (A.biUnion (neighbors N x)).card*((A.biUnion (neighbors N x)).card-1)+4 := by
  classical
  let P := fun a => (points N x a).offDiag
  let G := A.biUnion (neighbors N x)
  have hpos : ∀ a ∈ A, 0 < a ∧ a ≤ N := by
    intro a ha
    have h := Finset.mem_Icc.mp (hA ha)
    omega
  have hdisj : (A : Set ℕ).PairwiseDisjoint P := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro e hea heb
    obtain ⟨hua,hva,hne⟩ := Finset.mem_offDiag.mp hea
    obtain ⟨hub,hvb,_⟩ := Finset.mem_offDiag.mp heb
    exact hab (edge_unique hx (hpos a ha).1 (hpos b hb).1
      (hpos a ha).2 (hpos b hb).2 hne hua hva hub hvb)
  have hsub : A.biUnion P ⊆ G.offDiag := by
    intro e he
    obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hu,hv,hne⟩ := Finset.mem_offDiag.mp he
    exact Finset.mem_offDiag.mpr
      ⟨Finset.mem_biUnion.mpr ⟨a,ha,points_subset hx (hpos a ha).1 (hpos a ha).2 hu⟩,
       Finset.mem_biUnion.mpr ⟨a,ha,points_subset hx (hpos a ha).1 (hpos a ha).2 hv⟩,hne⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj,Finset.offDiag_card] at hcard
  have hpc : ∀ a ∈ A, (P a).card = if a=N then 2 else 6 := by
    intro a ha
    dsimp [P]
    rw [Finset.offDiag_card, points_card (hpos a ha).1]
    by_cases h : a=N
    · subst a
      simp
    · have hh : a < N := by have := (hpos a ha).2; omega
      simp [h,hh]
  have hsum := Finset.sum_congr rfl hpc
  rw [hsum] at hcard
  have hsumlower : 6*A.card ≤ (∑ a ∈ A, (if a=N then 2 else 6)) + 4 := by
    by_cases hN : N∈A
    · have hh : ∀ a ∈ A.erase N, (if a=N then 2 else 6) = (6:ℕ) := by
        intro a ha
        simp [(Finset.mem_erase.mp ha).1]
      have he := Finset.sum_erase_add A (fun a => if a=N then (2:ℕ) else 6) hN
      rw [Finset.sum_congr rfl hh] at he
      simp [Finset.card_erase_of_mem hN] at he
      have hc : 0 < A.card := Finset.card_pos.mpr ⟨N,hN⟩
      omega
    · have hh : ∀ a ∈ A, (if a=N then 2 else 6) = (6:ℕ) := by
        intro a ha
        have hne : a ≠ N := by rintro rfl; exact hN ha
        simp [hne]
      rw [Finset.sum_congr rfl hh]
      simp
      omega
  change 6*A.card ≤ G.card*(G.card-1)+4
  rw [Nat.mul_sub_left_distrib]
  omega

#print axioms points_subset
#print axioms edge_unique
#print axioms actual_pair_bound
end Erdos650
