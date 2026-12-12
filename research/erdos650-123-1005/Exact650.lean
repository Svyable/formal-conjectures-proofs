import Full650
set_option warningAsError true
namespace Erdos650

set_option maxRecDepth 100000 in
theorem code_mem (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < 8) :
    64*i+8*j+k ∈ AP8.codes := by
  have h : ∀ a b c : Fin 8, a.val < b.val → b.val < c.val →
      64*a.val+8*b.val+c.val ∈ AP8.codes := by decide +kernel
  exact h ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,hk⟩ hij hjk

/-- The only remaining Hall obstruction is impossible by the checked
eight-point arithmetic-progression packing theorem. -/
theorem nine_neighborhood (N : ℕ) (x : ℝ) (A : Finset ℕ)
    (hx : 1 ≤ x) (hA : A ⊆ Finset.Icc 1 N) (hcard : A.card = 9) :
    9 ≤ (A.biUnion (neighbors N x)).card := by
  classical
  let G := A.biUnion (neighbors N x)
  have hp := actual_pair_bound N x A hx hA
  change 6*A.card ≤ G.card*(G.card-1)+4 at hp
  have hg8 : 8 ≤ G.card := by
    have h := hall_pair_bound_nine A.card G.card (by omega) hp
    omega
  by_contra! hg9
  change G.card < 9 at hg9
  have hG : G.card = 8 := by omega
  let e := G.orderIsoOfFin hG
  let idx (b : ℕ) := if hb : b ∈ G then (e.symm ⟨b,hb⟩).val else 0
  let coord (i : ℕ) := if hi : i < 8 then (e ⟨i,hi⟩).val else 0
  let X (i : ℕ) : ℤ := (coord i : ℤ)
  have hidx : ∀ b ∈ G, idx b < 8 := by
    intro b hb
    simp [idx,hb]
  have hcoord : ∀ b ∈ G, coord (idx b) = b := by
    intro b hb
    have h := (e.symm ⟨b,hb⟩).isLt
    simp [idx,hb,coord,h]
  have hidxlt : ∀ b c, b ∈ G → c ∈ G → b < c → idx b < idx c := by
    intro b c hb hc hbc
    have h := e.symm.strictMono (show (⟨b,hb⟩ : G) < ⟨c,hc⟩ from hbc)
    simpa [idx,hb,hc] using h
  have hX : AP8.ordered X := by
    intro i hi
    have hi0 : i < 8 := by omega
    have hi1 : i+1 < 8 := by omega
    have hh := e.strictMono (show (⟨i,hi0⟩ : Fin 8) < ⟨i+1,hi1⟩ from by exact Nat.lt_succ_self i)
    have hh' : (e ⟨i,hi0⟩).val < (e ⟨i+1,hi1⟩).val := hh
    simp [X,coord,hi0,hi1]
  let T := A.erase N
  have hT : 8 ≤ T.card := by
    by_cases h : N ∈ A
    · simp [T,Finset.card_erase_of_mem h,hcard]
    · simp [T,Finset.erase_eq_of_notMem h,hcard]
  have htpos : ∀ a ∈ T, 0 < a ∧ a < N := by
    intro a ha
    have hh := Finset.mem_erase.mp ha
    have h' := Finset.mem_Icc.mp (hA hh.2)
    omega
  let Z := z N x
  have hpts : ∀ a ∈ T, Z a ∈ G ∧ Z a+a ∈ G ∧ Z a+2*a ∈ G := by
    intro a ha
    have h := htpos a ha
    have hmem : a ∈ A := (Finset.mem_erase.mp ha).2
    have hsub : points N x a ⊆ G := by
      intro b hb
      exact Finset.mem_biUnion.mpr ⟨a,hmem,points_subset hx h.1 h.2.le hb⟩
    exact ⟨hsub (by simp [points,h.2,Z]),hsub (by simp [points,h.2,Z]),
      hsub (by simp [points,h.2,Z])⟩
  let C (a : ℕ) := 64*idx (Z a) + 8*idx (Z a+a) + idx (Z a+2*a)
  have hdec : ∀ a ∈ T, AP8.first (C a) = idx (Z a) ∧
      AP8.middle (C a) = idx (Z a+a) ∧ AP8.last (C a) = idx (Z a+2*a) := by
    intro a ha
    have h := hpts a ha
    have h0 := hidx _ h.1
    have h1 := hidx _ h.2.1
    have h2 := hidx _ h.2.2
    simp only [C,AP8.first,AP8.middle,AP8.last]
    omega
  have hc_mem : ∀ a ∈ T, C a ∈ AP8.codes := by
    intro a ha
    have h := hpts a ha
    have hpos := (htpos a ha).1
    exact code_mem _ _ _ (hidxlt _ _ h.1 h.2.1 (by omega))
      (hidxlt _ _ h.2.1 h.2.2 (by omega)) (hidx _ h.2.2)
  have hc_real : ∀ a ∈ T, AP8.realized X (C a) := by
    intro a ha
    have h := hpts a ha
    have h' := hdec a ha
    unfold AP8.realized
    rw [h'.1,h'.2.1,h'.2.2]
    simp only [X,hcoord _ h.1,hcoord _ h.2.1,hcoord _ h.2.2]
    push_cast
    ring
  have hc_inj : Set.InjOn C (T : Set ℕ) := by
    intro a ha b hb hab
    have ha' := hdec a ha
    have hb' := hdec b hb
    have he0 := congrArg AP8.first hab
    have he1 := congrArg AP8.middle hab
    rw [ha'.1,hb'.1] at he0
    rw [ha'.2.1,hb'.2.1] at he1
    have he0' := congrArg coord he0
    have he1' := congrArg coord he1
    rw [hcoord _ (hpts a ha).1,hcoord _ (hpts b hb).1] at he0'
    rw [hcoord _ (hpts a ha).2.1,hcoord _ (hpts b hb).2.1] at he1'
    omega
  have hedge : ∀ a ∈ T, ∀ w ∈ AP8.edges (C a),
      (coord w.1,coord w.2) ∈ (points N x a).offDiag := by
    intro a ha w hw
    have h := hpts a ha
    have hd := hdec a ha
    have hp := htpos a ha
    simp only [AP8.edges,hd.1,hd.2.1,hd.2.2,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl <;>
      simp only [hcoord _ h.1,hcoord _ h.2.1,hcoord _ h.2.2] <;>
      apply Finset.mem_offDiag.mpr <;>
      refine ⟨by simp [points,hp.2,Z],by simp [points,hp.2,Z],by omega⟩
  let s := (T.image C).sort (· ≤ ·)
  have hslen : 8 ≤ s.length := by
    have hh := Finset.card_image_of_injOn hc_inj
    simpa [s,hh] using hT
  have hsnd : s.Nodup := by simp [s]
  have hs : ∀ t ∈ s, ∃ a ∈ T, C a = t := by
    intro t ht
    exact Finset.mem_image.mp (by simpa [s] using ht)
  apply AP8.packing_impossible hX s hslen hsnd
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := hs t ht
    exact hc_mem a ha
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := hs t ht
    exact hc_real a ha
  · intro t ht u hu hne w hwt hwu
    obtain ⟨a,ha,rfl⟩ := hs t ht
    obtain ⟨b,hb,rfl⟩ := hs u hu
    obtain ⟨hua,hva,hneq⟩ := Finset.mem_offDiag.mp (hedge a ha w hwt)
    obtain ⟨hub,hvb,_⟩ := Finset.mem_offDiag.mp (hedge b hb w hwu)
    have h := edge_unique hx (htpos a ha).1 (htpos b hb).1
      (htpos a ha).2.le (htpos b hb).2.le hneq hua hva hub hvb
    exact hne (congrArg C h)

theorem admissible_nine : Admissible3 9 9 := by
  classical
  intro N A hA hcard x hx
  let t : A → Finset ℕ := fun a => neighbors N x a.val
  have hB : ∀ S : Finset A, (S.image Subtype.val) ⊆ Finset.Icc 1 N := by
    intro S b hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
    exact hA a.property
  have hC : ∀ S : Finset A, (S.image Subtype.val).card = S.card :=
    fun S => Finset.card_image_of_injective _ Subtype.val_injective
  have hU : ∀ S : Finset A, (S.image Subtype.val).biUnion (neighbors N x) = S.biUnion t := by
    intro S
    ext b
    simp [Finset.mem_biUnion,t]
  have hpair : ∀ S : Finset A, 6*S.card ≤ (S.biUnion t).card*((S.biUnion t).card-1)+4 := by
    intro S
    simpa only [hC S,hU S] using actual_pair_bound N x (S.image Subtype.val) hx (hB S)
  have hfull : ∀ S : Finset A, S.card = 9 → 9 ≤ (S.biUnion t).card := by
    intro S hS
    simpa only [hU S] using nine_neighborhood N x (S.image Subtype.val) hx (hB S) (by rwa [hC S])
  obtain ⟨f,hf,hm⟩ := hall_full_of_pair_bound (ι := A) (β := ℕ)
    (by simp [hcard]) t hpair hfull
  let e : Fin 9 ≃ A := Fintype.equivOfCardEq (by simp [hcard])
  refine ⟨fun i => (e i).val, fun i => f (e i),
    Subtype.val_injective.comp e.injective,hf.comp e.injective,?_,?_,?_⟩
  · exact fun i => (e i).property
  · exact fun i => (mem_neighbors.mp (hm (e i))).1
  · exact fun i => (mem_neighbors.mp (hm (e i))).2

theorem f3_nine : f3 9 = 9 := by
  apply le_antisymm (f3_le 9)
  exact le_csSup ⟨9,fun r hr => admissible_le hr⟩ admissible_nine

#print axioms nine_neighborhood
#print axioms admissible_nine
#print axioms f3_nine

end Erdos650
