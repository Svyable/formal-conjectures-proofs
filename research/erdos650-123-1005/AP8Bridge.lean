import AP8

namespace Erdos650.AP8

theorem code_bounds : ∀ t ∈ codes, first t < middle t ∧ middle t < last t ∧ last t < 8 := by
  decide +kernel

theorem sorted_codes : codes.Pairwise (· < ·) := by decide +kernel

theorem ordered_lt {x : Nat → Int} (hx : ordered x) :
    ∀ i j, i < j → j < 8 → x i < x j := by
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hij hj
    by_cases he : i = j
    · subst i; exact hx j (by omega)
    · exact Int.lt_trans (ih (by omega) (by omega)) (hx j (by omega))

theorem ordered_le {x : Nat → Int} (hx : ordered x) {i j : Nat}
    (hij : i ≤ j) (hj : j < 8) : x i ≤ x j := by
  by_cases he : i = j
  · subst i; exact Int.le_refl _
  · exact Int.le_of_lt (ordered_lt hx i j (by omega) hj)

theorem no_endpoint_inversion {x : Nat → Int} (hx : ordered x)
    {t u : Nat} (ht : t ∈ codes) (hu : u ∈ codes)
    (hrt : realized x t) (hru : realized x u)
    (hedge : ∀ e ∈ edges t, e ∉ edges u) :
    ¬ (first t ≤ first u ∧ last t ≤ last u ∧ middle u ≤ middle t) := by
  intro h
  obtain ⟨hft,hmt,hlt⟩ := code_bounds t ht
  obtain ⟨hfu,hmu,hlu⟩ := code_bounds u hu
  have hne : first t ≠ first u ∨ last t ≠ last u := by
    by_cases hf : first t = first u
    · right
      intro hl
      exact hedge (first t,last t) (by simp [edges]) (by simp [edges,hf,hl])
    · exact Or.inl hf
  have hf := ordered_le hx h.1 (by omega : first u < 8)
  have hl := ordered_le hx h.2.1 hlu
  have hm := ordered_le hx h.2.2 (by omega : middle t < 8)
  unfold realized at hrt hru
  rcases hne with hn | hn
  · have hh := ordered_lt hx (first t) (first u) (by omega) (by omega)
    omega
  · have hh := ordered_lt hx (last t) (last u) (by omega) hlu
    omega

theorem compatible_of_realized {x : Nat → Int} (hx : ordered x)
    {t u : Nat} (ht : t ∈ codes) (hu : u ∈ codes) (htu : t < u)
    (hrt : realized x t) (hru : realized x u)
    (hedge : ∀ e ∈ edges t, e ∉ edges u) :
    compatible t u = true := by
  have hrev : ∀ e ∈ edges u, e ∉ edges t :=
    fun e he ht => hedge e ht he
  have hn := no_endpoint_inversion hx ht hu hrt hru hedge
  have hn' := no_endpoint_inversion hx hu ht hru hrt hrev
  simp [compatible, htu, hn, hn', List.all_eq_true]; exact fun a b => hedge (a,b)

theorem packing_impossible {x : Nat → Int} (hx : ordered x)
    (s : List Nat) (hlen : 8 ≤ s.length) (hnd : s.Nodup)
    (hmem : ∀ t ∈ s, t ∈ codes)
    (hr : ∀ t ∈ s, realized x t)
    (hd : ∀ t ∈ s, ∀ u ∈ s, t ≠ u → ∀ e ∈ edges t, e ∉ edges u) :
    False := by
  let l := codes.filter (fun t => s.contains t)
  have hl : s ⊆ l := by
    intro t ht
    exact List.mem_filter.mpr ⟨hmem t ht, by simpa using ht⟩
  have hlen' : 8 ≤ l.length := Nat.le_trans hlen (hnd.length_le_of_subset hl)
  let r := l.take 8
  have hrs : r ⊆ s := by
    intro t ht
    have he := List.mem_of_mem_take ht
    have hh := (List.mem_filter.mp he).2
    simpa using hh
  have hrc : r ⊆ codes := fun t ht => hmem t (hrs ht)
  have hpair := sorted_codes.sublist (List.Sublist.trans
    (List.take_sublist (l := l) 8) (List.filter_sublist (l := codes) (p := fun t => s.contains t)))
  have hpair' : r.Pairwise (fun t u => compatible t u = true) := by
    have aux : ∀ (rs : List Nat), rs ⊆ s → rs.Pairwise (· < ·) →
      rs.Pairwise (fun t u => compatible t u = true) := by
      intro rs
      induction rs with
      | nil => simp
      | cons t rs ih =>
        intro hsub hp
        rw [List.pairwise_cons] at hp ⊢
        refine ⟨?_, ih (fun a ha => hsub (by simp [ha])) hp.2⟩
        intro u hu
        have ht' := hsub (by simp : t ∈ t::rs)
        have hu' := hsub (by simp [hu] : u ∈ t::rs)
        exact compatible_of_realized hx (hmem t ht') (hmem u hu') (hp.1 u hu)
          (hr t ht') (hr u hu') (hd t ht' u hu' (by have := hp.1 u hu; omega))
    exact aux r hrs hpair
  apply no_eight_progressions x hx r
  · change (l.take 8).length = 8
    rw [List.length_take]
    exact Nat.min_eq_left hlen'
  · exact hrc
  · exact hpair'
  · intro t ht
    exact hr t (hrs ht)

#print axioms compatible_of_realized
#print axioms packing_impossible

end Erdos650.AP8
