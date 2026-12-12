import Mathlib.Tactic

/-!
# Exact blockers for adjoining an integer to a strong Sidon set

The integer set is a predicate, so no cardinality or finite-search assumption
is hidden in the classification. Midpoint blockers are retained explicitly.
Original formalization, with AI assistance, 2026. Apache-2.0.
-/

namespace SidonBlockers

/-- Strong Sidon: diagonal sums are included. -/
def StrongSidon (A : ℤ → Prop) : Prop :=
  ∀ a b c d, A a → A b → A c → A d → a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def adjoin (A : ℤ → Prop) (x t : ℤ) : Prop := t = x ∨ A t

def TripleBlocker (A : ℤ → Prop) (x : ℤ) : Prop :=
  ∃ a b c, A a ∧ A b ∧ A c ∧ x = a + b - c

def MidpointBlocker (A : ℤ → Prop) (x : ℤ) : Prop :=
  ∃ a b, A a ∧ A b ∧ a ≠ b ∧ 2 * x = a + b

/-- If neither kind of collision exists, adjoining an outside integer is safe. -/
theorem adjoin_strongSidon_of_no_blocker (A : ℤ → Prop) (x : ℤ)
    (hA : StrongSidon A) (hx : ¬ A x)
    (ht : ¬ TripleBlocker A x) (hm : ¬ MidpointBlocker A x) :
    StrongSidon (adjoin A x) := by
  have hno3 : ∀ a b c, A a → A b → A c → x ≠ a + b - c := by
    intro a b c ha hb hc he
    exact ht ⟨a, b, c, ha, hb, hc, he⟩
  have hno2 : ∀ a b, A a → A b → 2 * x ≠ a + b := by
    intro a b ha hb he
    by_cases hab : a = b
    · have hxa : x = a := by omega
      apply hx
      rw [hxa]
      exact ha
    · exact hm ⟨a, b, ha, hb, hab, he⟩
  intro a b c d ha hb hc hd he
  rcases ha with haeq | ha <;> rcases hb with hbeq | hb <;>
    rcases hc with hceq | hc <;> rcases hd with hdeq | hd
  · exact Or.inl ⟨by omega, by omega⟩
  · exfalso
    apply hx
    have hdx : d = x := by omega
    simpa [hdx] using hd
  · exfalso
    apply hx
    have hcx : c = x := by omega
    simpa [hcx] using hc
  · exact False.elim (hno2 c d hc hd (by omega))
  · exfalso
    apply hx
    have hbx : b = x := by omega
    simpa [hbx] using hb
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact False.elim (hno3 c d b hc hd hb (by omega))
  · exfalso
    apply hx
    have hax : a = x := by omega
    simpa [hax] using ha
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact False.elim (hno3 c d a hc hd ha (by omega))
  · exact False.elim (hno2 a b ha hb (by omega))
  · exact False.elim (hno3 a b d ha hb hd (by omega))
  · exact False.elim (hno3 a b c ha hb hc (by omega))
  · exact hA a b c d ha hb hc hd he

/-- Exact classification of the obstruction to adjoining an outside integer. -/
theorem blocker_of_adjoin_not_strongSidon (A : ℤ → Prop) (x : ℤ)
    (hA : StrongSidon A) (hx : ¬ A x)
    (hbad : ¬ StrongSidon (adjoin A x)) :
    TripleBlocker A x ∨ MidpointBlocker A x := by
  by_contra h
  have ht : ¬ TripleBlocker A x := fun ht => h (Or.inl ht)
  have hm : ¬ MidpointBlocker A x := fun hm => h (Or.inr hm)
  exact hbad (adjoin_strongSidon_of_no_blocker A x hA hx ht hm)

/-- Each listed blocker really prevents adjoining the point. -/
theorem not_strongSidon_adjoin_of_blocker (A : ℤ → Prop) (x : ℤ)
    (hx : ¬ A x) (hb : TripleBlocker A x ∨ MidpointBlocker A x) :
    ¬ StrongSidon (adjoin A x) := by
  intro hS
  rcases hb with ⟨a, b, c, ha, hb, hc, he⟩ | ⟨a, b, ha, hb, _, he⟩
  · have h := hS x c a b (Or.inl rfl) (Or.inr hc) (Or.inr ha) (Or.inr hb) (by omega)
    rcases h with h | h
    · apply hx
      rw [h.1]
      exact ha
    · apply hx
      rw [h.1]
      exact hb
  · have h := hS x x a b (Or.inl rfl) (Or.inl rfl) (Or.inr ha) (Or.inr hb) (by omega)
    rcases h with h | h
    · apply hx
      rw [h.1]
      exact ha
    · apply hx
      rw [h.1]
      exact hb

/-- Maximality by inclusion among all strong Sidon subsets of an ambient set. -/
def MaximalStrongSidonIn (ambient A : ℤ → Prop) : Prop :=
  (∀ t, A t → ambient t) ∧ StrongSidon A ∧
    ∀ B : ℤ → Prop, (∀ t, A t → B t) → (∀ t, B t → ambient t) →
      StrongSidon B → ∀ t, B t → A t

/-- Every ambient point is occupied, a signed triple, or a genuine midpoint. -/
theorem maximal_coverage (ambient A : ℤ → Prop)
    (hmax : MaximalStrongSidonIn ambient A) (x : ℤ) (hxamb : ambient x) :
    A x ∨ TripleBlocker A x ∨ MidpointBlocker A x := by
  by_cases hx : A x
  · exact Or.inl hx
  · apply Or.inr
    apply blocker_of_adjoin_not_strongSidon A x hmax.2.1 hx
    intro hS
    have hsub : ∀ t, adjoin A x t → ambient t := by
      intro t ht
      rcases ht with rfl | ht
      · exact hxamb
      · exact hmax.1 t ht
    exact hx (hmax.2.2 (adjoin A x) (fun _ ht => Or.inr ht) hsub hS x (Or.inl rfl))

def twoEndpoints (t : ℤ) : Prop := t = 1 ∨ t = 3

theorem twoEndpoints_strongSidon : StrongSidon twoEndpoints := by
  intro a b c d ha hb hc hd he
  dsimp [twoEndpoints] at ha hb hc hd
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd <;> omega

/-- A={1,3} is maximal inside the integer interval [1,3]. -/
theorem twoEndpoints_maximal :
    MaximalStrongSidonIn (fun t => 1 ≤ t ∧ t ≤ 3) twoEndpoints := by
  refine ⟨?_, twoEndpoints_strongSidon, ?_⟩
  · intro t ht
    dsimp [twoEndpoints] at ht
    omega
  · intro B hAB hBI hB t ht
    have hi := hBI t ht
    by_cases hta : twoEndpoints t
    · exact hta
    · have ht2 : t = 2 := by
        dsimp [twoEndpoints] at hta
        omega
      have hb1 : B 1 := hAB 1 (Or.inl rfl)
      have hb3 : B 3 := hAB 3 (Or.inr rfl)
      have hb2 : B 2 := by simpa [ht2] using ht
      have hc := hB 1 3 2 2 hb1 hb3 hb2 hb2 (by decide)
      rcases hc with hc | hc <;> omega

/-- Falsifier for omitting midpoint blockers: 2 is absent from A+A-A. -/
theorem midpoint_only_falsifier :
    MidpointBlocker twoEndpoints 2 ∧ ¬ TripleBlocker twoEndpoints 2 := by
  constructor
  · exact ⟨1, 3, Or.inl rfl, Or.inr rfl, by decide, by decide⟩
  · rintro ⟨a, b, c, ha, hb, hc, he⟩
    dsimp [twoEndpoints] at ha hb hc
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      rcases hc with hc | hc <;> omega

#print axioms adjoin_strongSidon_of_no_blocker
#print axioms blocker_of_adjoin_not_strongSidon
#print axioms not_strongSidon_adjoin_of_blocker
#print axioms maximal_coverage
#print axioms twoEndpoints_strongSidon
#print axioms twoEndpoints_maximal
#print axioms midpoint_only_falsifier

end SidonBlockers
