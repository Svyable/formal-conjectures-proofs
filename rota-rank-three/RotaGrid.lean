module

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto
public import RotaCertificate
public import RotaDouble

/-!
# From matroid basis exchange to transversal columns

Use the two certificates in succession, changing the labels inside the
three rows between them. The ambient type is arbitrary.
-/
@[expose] public section

namespace RotaThree

variable {α : Type*} {n : ℕ} {M : Matroid α}

/-- A rectangular presentation of disjoint bases. -/
structure Grid (M : Matroid α) (A : Fin n → Fin n → α) : Prop where
  one : ∀ {i j k l}, A i j = A k l → i = k ∧ j = l
  row : ∀ i, M.IsBase (Set.range (A i))

def Layout (M : Matroid α) (A : Fin n → Fin n → α) : Prop :=
  ∃ σ : Fin n → Equiv.Perm (Fin n), ∀ j, M.IsBase (Set.range fun i => A i (σ i j))

theorem Grid.reorder {A : Fin n → Fin n → α} (h : Grid M A)
    (σ : Fin n → Equiv.Perm (Fin n)) : Grid M (fun i j => A i (σ i j)) := by
  constructor
  · intro i j k l eq
    obtain ⟨rfl, he⟩ := h.one eq
    exact ⟨rfl, (σ i).injective he⟩
  · intro i
    have e : Set.range (fun j => A i (σ i j)) = Set.range (A i) := by
      ext a
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨(σ i).symm j, by simp⟩
    rw [e]
    exact h.row i

def table (M : Matroid α) (g : L → α) : Table :=
  fun x y z => M.IsBase {g x, g y, g z}

theorem add_iff (M : Matroid α) (g : L → α) (x y z : L) :
    add (table M g) x y z ↔ x ≠ y ∧ x ≠ z ∧ M.IsBase {g x, g y, g z} := by
  have h₁ : ({g y, g x, g z} : Set α) = {g x, g y, g z} := by
    ext; simp only [Set.mem_insert_iff]; tauto
  have h₂ : ({g y, g z, g x} : Set α) = {g x, g y, g z} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  unfold add table
  split
  · tauto
  · simp only [h₁, h₂, ite_self]
    tauto

def rc (k : L) : I × I :=
  (⟨k.val / 3, by omega⟩, ⟨k.val % 3, by omega⟩)

theorem rc_coord : ∀ i j, rc (coord i j) = (i,j) := by decide
theorem coord_rc : ∀ x, coord (rc x).1 (rc x).2 = x := by decide

def pack (A : I → I → α) (x : L) : α := A (rc x).1 (rc x).2

theorem range3 (f : I → α) : Set.range f = {f 0, f 1, f 2} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl|rfl|rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem Grid.rules {A : I → I → α} (h : Grid M A) : Rules (table M (pack A)) := by
  have rows (i : I) : M.IsBase {A i 0, A i 1, A i 2} := by
    rw [← range3]
    exact h.row i
  let g := pack A
  have inj : Function.Injective g := by
    intro x y eq
    obtain ⟨hi, hj⟩ := h.one (show A (rc x).1 (rc x).2 = A (rc y).1 (rc y).2 from eq)
    exact (coord_rc x).symm.trans ((congrArg₂ coord hi hj).trans (coord_rc y))
  refine ⟨rows 0, rows 1, rows 2, ?_⟩
  rintro x b c d e f ⟨xd, xe, xf⟩ hx hk nd ne nf
  obtain ⟨xb, xc, hx'⟩ := (add_iff M g x b c).mp hx
  change M.IsBase {g d, g e, g f} at hk
  obtain ⟨a, ⟨ha, hout⟩, ha'⟩ := hx'.exchange hk
    (show g x ∈ ({g x, g b, g c} : Set α) \ {g d, g e, g f} by
      simp [inj.eq_iff, xd, xe, xf])
  have diff : ({g x, g b, g c} : Set α) \ {g x} = {g b, g c} := by
    ext z
    have h₁ := inj.ne xb
    have h₂ := inj.ne xc
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  rw [diff] at ha'
  have use (y : L) (hy : a = g y) (no : ¬add (table M g) y b c) : False := by
    subst a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hout
    exact no ((add_iff M g y b c).mpr
      ⟨fun eq => hout.2.1 (congrArg g eq), fun eq => hout.2.2 (congrArg g eq), ha'⟩)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with hd|he|hf
  · exact use d hd nd
  · exact use e he ne
  · exact use f hf nf

noncomputable def π (p q r : Code) (i : I) : Equiv.Perm I :=
  let s := if i = 0 then p else if i = 1 then q else r
  Equiv.ofBijective (perm s) (Finite.injective_iff_bijective.mp (fun _ _ => perm_inj s _ _))

theorem col_iff (M : Matroid α) (A : I → I → α) (p q r : Code) (j : I) :
    col (table M (pack A)) p q r j ↔
      M.IsBase (Set.range fun i => A i (π p q r i j)) := by
  rw [range3]
  simp only [col, table, pack, rc_coord]
  rfl

theorem Grid.three {A : I → I → α} (h : Grid M A) : Layout M A := by
  obtain ⟨a, b, c, h₀, h₁⟩ : ∃ p q r, col (table M (pack A)) p q r 0 ∧
      col (table M (pack A)) p q r 1 := by
    by_contra no
    exact pair _ h.rules fun p q r u v => no ⟨p,q,r,u,v⟩
  let D := fun i j => A i (π a b c i j)
  have hD : Grid M D := h.reorder _
  have first := (col_iff M A a b c 0).mp h₀
  have second := (col_iff M A a b c 1).mp h₁
  rw [range3] at first second
  obtain ⟨p, q, r, u, v, w⟩ : ∃ p q r, col (table M (pack D)) p q r 0 ∧
      col (table M (pack D)) p q r 1 ∧ col (table M (pack D)) p q r 2 := by
    by_contra no
    exact finish _ hD.rules first second fun p q r x y z => no ⟨p,q,r,x,y,z⟩
  refine ⟨fun i => (π p q r i).trans (π a b c i), fun j => (col_iff M D p q r j).mp ?_⟩
  fin_cases j
  · exact u
  · exact v
  · exact w

theorem range2 (f : Fin 2 → α) : Set.range f = {f 0, f 1} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl|rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem neighbor {a b c d : α} (h : M.IsBase {a,b}) (k : M.IsBase {c,d})
    (ab : a ≠ b) (bc : b ≠ c) (bd : b ≠ d) :
    M.IsBase {a,c} ∨ M.IsBase {a,d} := by
  obtain ⟨y, ⟨hy, _⟩, e⟩ := h.exchange k
    (show b ∈ ({a,b} : Set α) \ {c,d} by simp [bc, bd])
  have diff : ({a,b} : Set α) \ {b} = {a} := by
    ext; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind
  rw [diff, Set.pair_comm] at e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl
  · exact .inl e
  · exact .inr e

theorem Grid.two {A : Fin 2 → Fin 2 → α} (h : Grid M A) : Layout M A := by
  have row (i : Fin 2) := h.row i
  simp only [range2] at row
  have rev (i : Fin 2) : M.IsBase {A i 1, A i 0} := by
    rw [Set.pair_comm]; exact row i
  have diff (i : Fin 2) : A i 0 ≠ A i 1 := fun e => absurd (h.one e).2 (by decide)
  have cross (i j : Fin 2) : A 0 i ≠ A 1 j := fun e => absurd (h.one e).1 (by decide)
  have e₀ := neighbor (row 0) (row 1) (diff _) (cross _ _) (cross _ _)
  have e₁ := neighbor (rev 0) (row 1) (diff _).symm (cross _ _) (cross _ _)
  have f₀ := neighbor (row 1) (row 0) (diff _) (cross _ _).symm (cross _ _).symm
  have f₁ := neighbor (rev 1) (row 0) (diff _).symm (cross _ _).symm (cross _ _).symm
  rw [Set.pair_comm (A 1 0) (A 0 0), Set.pair_comm (A 1 0) (A 0 1)] at f₀
  rw [Set.pair_comm (A 1 1) (A 0 0), Set.pair_comm (A 1 1) (A 0 1)] at f₁
  have matching : (M.IsBase {A 0 0, A 1 0} ∧ M.IsBase {A 0 1, A 1 1}) ∨
      (M.IsBase {A 0 0, A 1 1} ∧ M.IsBase {A 0 1, A 1 0}) := by tauto
  rcases matching with ⟨u,v⟩|⟨u,v⟩
  · refine ⟨fun _ => Equiv.refl _, fun j => ?_⟩
    rw [range2]
    fin_cases j
    · exact u
    · exact v
  · refine ⟨fun i => if i = 0 then Equiv.refl _ else Equiv.swap 0 1, fun j => ?_⟩
    rw [range2]
    fin_cases j
    · exact u
    · exact v

theorem Grid.layout {A : Fin n → Fin n → α} (h : Grid M A) (hn : n ≤ 3) :
    Layout M A := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl|rfl
  · exact ⟨fun _ => Equiv.refl _, fun j => Fin.elim0 j⟩
  · refine ⟨fun _ => Equiv.refl _, fun j => ?_⟩
    have eq : (fun i => A i ((Equiv.refl (Fin 1)) j)) = A j := by
      funext i
      rw [Subsingleton.elim i j]
      rfl
    rw [eq]
    exact h.row j
  · exact h.two
  · exact h.three

/-- Two layouts can be chosen so no column of one selects the same three
positions as any column of the other. This conclusion concerns the pair
chosen jointly. Neither layout is prescribed. -/
theorem Grid.separated {A : I → I → α} (h : Grid M A) :
    ∃ σ τ : I → Equiv.Perm I,
      (∀ j, M.IsBase (Set.range fun i => A i (σ i j))) ∧
      (∀ j, M.IsBase (Set.range fun i => A i (τ i j))) ∧
      ∀ j k, ¬ ∀ i, σ i j = τ i k := by
  obtain ⟨ρ, base⟩ := h.three
  let D := fun i j => A i (ρ i j)
  have hD : Grid M D := h.reorder _
  have cols (j : I) : M.IsBase {D 0 j, D 1 j, D 2 j} := by
    rw [← range3 (fun i => D i j)]
    exact base j
  let P := table M (pack D)
  by_contra no
  apply double P hD.rules (cols 0) (cols 1) (cols 2)
  intro a b c d sep u v w x y z
  apply no
  refine ⟨fun i => (π 0 a b i).trans (ρ i), fun i => (π 0 c d i).trans (ρ i),
    fun j => (col_iff M D 0 a b j).mp ?_, fun j => (col_iff M D 0 c d j).mp ?_, ?_⟩
  · fin_cases j
    · exact u
    · exact v
    · exact w
  · fin_cases j
    · exact x
    · exact y
    · exact z
  · intro j k he
    have e (i : I) : π 0 a b i j = π 0 c d i k := (ρ i).injective (he i)
    have jk : j = k := perm_inj 0 j k (e 0)
    subst k
    exact sep j (e 1) (e 2)

end RotaThree
