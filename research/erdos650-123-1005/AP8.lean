import Lean

namespace Erdos650.AP8

def first (t : Nat) : Nat := t / 64
def middle (t : Nat) : Nat := t / 8 % 8
def last (t : Nat) : Nat := t % 8
def edges (t : Nat) : List (Nat × Nat) :=
  [(first t,middle t),(first t,last t),(middle t,last t)]

def compatible (t u : Nat) : Bool :=
  decide (t < u) &&
  (edges t).all (fun e => !(edges u).contains e) &&
  !(decide (first t ≤ first u ∧ last t ≤ last u ∧ middle u ≤ middle t)) &&
  !(decide (first u ≤ first t ∧ last u ≤ last t ∧ middle t ≤ middle u))

def codes : List Nat := [10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 28, 29, 30, 31, 37, 38, 39, 46, 47, 55, 83, 84, 85, 86, 87, 92, 93, 94, 95, 101, 102, 103, 110, 111, 119, 156, 157, 158, 159, 165, 166, 167, 174, 175, 183, 229, 230, 231, 238, 239, 247, 302, 303, 311, 375]

def cliques : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, l => l.flatMap fun t =>
      (cliques k (l.filter (compatible t))).map (fun s => t :: s)

theorem cliques_complete (s l : List Nat)
    (hmem : ∀ t ∈ s, t ∈ l)
    (hp : s.Pairwise (fun t u => compatible t u = true)) :
    s ∈ cliques s.length l := by
  induction s generalizing l with
  | nil => simp [cliques]
  | cons t s ih =>
    rw [List.pairwise_cons] at hp
    rw [List.length_cons, cliques]
    apply List.mem_flatMap.mpr
    refine ⟨t, hmem t (by simp), ?_⟩
    apply List.mem_map.mpr
    refine ⟨s, ?_, rfl⟩
    exact ih (l.filter (compatible t))
      (fun u hu => List.mem_filter.mpr ⟨hmem u (by simp [hu]), hp.1 u hu⟩)
      hp.2

def survivors : List (List Nat) := [[10, 29, 39, 102, 111, 156, 174, 247], [11, 21, 39, 102, 111, 156, 183, 238], [11, 22, 39, 84, 111, 157, 247, 302], [12, 21, 31, 94, 111, 156, 183, 302], [12, 22, 31, 83, 111, 165, 238, 311], [12, 22, 31, 85, 94, 167, 229, 375], [13, 22, 31, 84, 94, 175, 229, 311], [13, 22, 31, 94, 103, 156, 175, 302], [13, 22, 39, 83, 102, 175, 229, 247], [21, 30, 39, 83, 102, 111, 183, 229]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem enumeration : cliques 8 codes = survivors := by
  decide +kernel

def realized (x : Nat → Int) (t : Nat) : Prop :=
  x (first t) + x (last t) = 2 * x (middle t)

def ordered (x : Nat → Int) : Prop :=
  ∀ i, i < 7 → x i < x (i+1)

theorem survivor_impossible (x : Nat → Int) (hx : ordered x) (s : List Nat)
    (hs : s ∈ survivors) (hr : ∀ t ∈ s, realized x t) : False := by
  have h0 : x 0 < x 1 := hx 0 (by decide)
  have h1 : x 1 < x 2 := hx 1 (by decide)
  have h2 : x 2 < x 3 := hx 2 (by decide)
  have h3 : x 3 < x 4 := hx 3 (by decide)
  have h4 : x 4 < x 5 := hx 4 (by decide)
  have h5 : x 5 < x 6 := hx 5 (by decide)
  have h6 : x 6 < x 7 := hx 6 (by decide)
  simp only [survivors, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have e0 : x 0 + x 2 = 2 * x 1 := hr 10 (by decide)
    have e1 : x 0 + x 5 = 2 * x 3 := hr 29 (by decide)
    have e2 : x 0 + x 7 = 2 * x 4 := hr 39 (by decide)
    have e3 : x 1 + x 6 = 2 * x 4 := hr 102 (by decide)
    have e4 : x 1 + x 7 = 2 * x 5 := hr 111 (by decide)
    have e5 : x 2 + x 4 = 2 * x 3 := hr 156 (by decide)
    have e6 : x 2 + x 6 = 2 * x 5 := hr 174 (by decide)
    have e7 : x 3 + x 7 = 2 * x 6 := hr 247 (by decide)
    omega
  ·
    have e0 : x 0 + x 3 = 2 * x 1 := hr 11 (by decide)
    have e1 : x 0 + x 5 = 2 * x 2 := hr 21 (by decide)
    have e2 : x 0 + x 7 = 2 * x 4 := hr 39 (by decide)
    have e3 : x 1 + x 6 = 2 * x 4 := hr 102 (by decide)
    have e4 : x 1 + x 7 = 2 * x 5 := hr 111 (by decide)
    have e5 : x 2 + x 4 = 2 * x 3 := hr 156 (by decide)
    have e6 : x 2 + x 7 = 2 * x 6 := hr 183 (by decide)
    have e7 : x 3 + x 6 = 2 * x 5 := hr 238 (by decide)
    omega
  ·
    have e0 : x 0 + x 3 = 2 * x 1 := hr 11 (by decide)
    have e1 : x 0 + x 6 = 2 * x 2 := hr 22 (by decide)
    have e2 : x 0 + x 7 = 2 * x 4 := hr 39 (by decide)
    have e3 : x 1 + x 4 = 2 * x 2 := hr 84 (by decide)
    have e4 : x 1 + x 7 = 2 * x 5 := hr 111 (by decide)
    have e5 : x 2 + x 5 = 2 * x 3 := hr 157 (by decide)
    have e6 : x 3 + x 7 = 2 * x 6 := hr 247 (by decide)
    have e7 : x 4 + x 6 = 2 * x 5 := hr 302 (by decide)
    omega
  ·
    have e0 : x 0 + x 4 = 2 * x 1 := hr 12 (by decide)
    have e1 : x 0 + x 5 = 2 * x 2 := hr 21 (by decide)
    have e2 : x 0 + x 7 = 2 * x 3 := hr 31 (by decide)
    have e3 : x 1 + x 6 = 2 * x 3 := hr 94 (by decide)
    have e4 : x 1 + x 7 = 2 * x 5 := hr 111 (by decide)
    have e5 : x 2 + x 4 = 2 * x 3 := hr 156 (by decide)
    have e6 : x 2 + x 7 = 2 * x 6 := hr 183 (by decide)
    have e7 : x 4 + x 6 = 2 * x 5 := hr 302 (by decide)
    omega
  ·
    have e0 : x 0 + x 4 = 2 * x 1 := hr 12 (by decide)
    have e1 : x 0 + x 6 = 2 * x 2 := hr 22 (by decide)
    have e2 : x 0 + x 7 = 2 * x 3 := hr 31 (by decide)
    have e3 : x 1 + x 3 = 2 * x 2 := hr 83 (by decide)
    have e4 : x 1 + x 7 = 2 * x 5 := hr 111 (by decide)
    have e5 : x 2 + x 5 = 2 * x 4 := hr 165 (by decide)
    have e6 : x 3 + x 6 = 2 * x 5 := hr 238 (by decide)
    have e7 : x 4 + x 7 = 2 * x 6 := hr 311 (by decide)
    omega
  ·
    have e0 : x 0 + x 4 = 2 * x 1 := hr 12 (by decide)
    have e1 : x 0 + x 6 = 2 * x 2 := hr 22 (by decide)
    have e2 : x 0 + x 7 = 2 * x 3 := hr 31 (by decide)
    have e3 : x 1 + x 5 = 2 * x 2 := hr 85 (by decide)
    have e4 : x 1 + x 6 = 2 * x 3 := hr 94 (by decide)
    have e5 : x 2 + x 7 = 2 * x 4 := hr 167 (by decide)
    have e6 : x 3 + x 5 = 2 * x 4 := hr 229 (by decide)
    have e7 : x 5 + x 7 = 2 * x 6 := hr 375 (by decide)
    omega
  ·
    have e0 : x 0 + x 5 = 2 * x 1 := hr 13 (by decide)
    have e1 : x 0 + x 6 = 2 * x 2 := hr 22 (by decide)
    have e2 : x 0 + x 7 = 2 * x 3 := hr 31 (by decide)
    have e3 : x 1 + x 4 = 2 * x 2 := hr 84 (by decide)
    have e4 : x 1 + x 6 = 2 * x 3 := hr 94 (by decide)
    have e5 : x 2 + x 7 = 2 * x 5 := hr 175 (by decide)
    have e6 : x 3 + x 5 = 2 * x 4 := hr 229 (by decide)
    have e7 : x 4 + x 7 = 2 * x 6 := hr 311 (by decide)
    omega
  ·
    have e0 : x 0 + x 5 = 2 * x 1 := hr 13 (by decide)
    have e1 : x 0 + x 6 = 2 * x 2 := hr 22 (by decide)
    have e2 : x 0 + x 7 = 2 * x 3 := hr 31 (by decide)
    have e3 : x 1 + x 6 = 2 * x 3 := hr 94 (by decide)
    have e4 : x 1 + x 7 = 2 * x 4 := hr 103 (by decide)
    have e5 : x 2 + x 4 = 2 * x 3 := hr 156 (by decide)
    have e6 : x 2 + x 7 = 2 * x 5 := hr 175 (by decide)
    have e7 : x 4 + x 6 = 2 * x 5 := hr 302 (by decide)
    omega
  ·
    have e0 : x 0 + x 5 = 2 * x 1 := hr 13 (by decide)
    have e1 : x 0 + x 6 = 2 * x 2 := hr 22 (by decide)
    have e2 : x 0 + x 7 = 2 * x 4 := hr 39 (by decide)
    have e3 : x 1 + x 3 = 2 * x 2 := hr 83 (by decide)
    have e4 : x 1 + x 6 = 2 * x 4 := hr 102 (by decide)
    have e5 : x 2 + x 7 = 2 * x 5 := hr 175 (by decide)
    have e6 : x 3 + x 5 = 2 * x 4 := hr 229 (by decide)
    have e7 : x 3 + x 7 = 2 * x 6 := hr 247 (by decide)
    omega
  ·
    have e0 : x 0 + x 5 = 2 * x 2 := hr 21 (by decide)
    have e1 : x 0 + x 6 = 2 * x 3 := hr 30 (by decide)
    have e2 : x 0 + x 7 = 2 * x 4 := hr 39 (by decide)
    have e3 : x 1 + x 3 = 2 * x 2 := hr 83 (by decide)
    have e4 : x 1 + x 6 = 2 * x 4 := hr 102 (by decide)
    have e5 : x 1 + x 7 = 2 * x 5 := hr 111 (by decide)
    have e6 : x 2 + x 7 = 2 * x 6 := hr 183 (by decide)
    have e7 : x 3 + x 5 = 2 * x 4 := hr 229 (by decide)
    omega

theorem no_eight_progressions (x : Nat → Int) (hx : ordered x)
    (s : List Nat) (hlen : s.length = 8)
    (hmem : ∀ t ∈ s, t ∈ codes)
    (hp : s.Pairwise (fun t u => compatible t u = true))
    (hr : ∀ t ∈ s, realized x t) : False := by
  have hc := cliques_complete s codes hmem hp
  rw [hlen, enumeration] at hc
  exact survivor_impossible x hx s hc hr

#print axioms cliques_complete
#print axioms enumeration
#print axioms no_eight_progressions
end Erdos650.AP8
