module

/-!
# Rank three on nine labels

The three input rows are 012, 345 and 678. A proposition on an increasing
triple records whether it is a basis. The only clauses needed besides the
three given bases are instances of ordinary basis exchange.
-/
@[expose] public section
namespace RotaThree
abbrev I := Fin 3
abbrev L := Fin 9
abbrev Code := Fin 6
abbrev Table := L → L → L → Prop

def coord (i j : I) : L := ⟨3*i.val+j.val, by omega⟩

def pick (a b c : I) (i : I) : I :=
  match i.val with | 0 => a | 1 => b | _ => c

def perm (p : Code) : I → I :=
  match p.val with
  | 0 => pick 0 1 2
  | 1 => pick 0 2 1
  | 2 => pick 1 0 2
  | 3 => pick 1 2 0
  | 4 => pick 2 0 1
  | _ => pick 2 1 0

theorem perm_inj : ∀ (p : Code) (i j : I), perm p i = perm p j → i = j := by decide

def col (P : Table) (p q r : Code) (j : I) : Prop :=
  P (coord 0 (perm p j)) (coord 1 (perm q j)) (coord 2 (perm r j))

/-- Insert x into a sorted pair b,c. A repeated label cannot extend a pair. -/
def add (P : Table) (x b c : L) : Prop :=
  if x = b ∨ x = c then False
  else if x < b then P x b c else if x < c then P b x c else P b c x

structure Rules (P : Table) : Prop where
  top : P 0 1 2
  middle : P 3 4 5
  bottom : P 6 7 8
  exchange : ∀ x b c d e f, x ≠ d ∧ x ≠ e ∧ x ≠ f →
    add P x b c → P d e f → ¬add P d b c → ¬add P e b c → ¬add P f b c → False

def NoPair (P : Table) :=
  ∀ p q r, col P p q r 0 → col P p q r 1 → False

def NoLayout (P : Table) :=
  ∀ p q r, col P p q r 0 → col P p q r 1 → col P p q r 2 → False

end RotaThree
