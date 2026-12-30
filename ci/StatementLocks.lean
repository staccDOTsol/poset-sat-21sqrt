import PosetSatNPlus

/- Recheck the public types independently of their compiled dependencies. -/
namespace StatementLocks
open PosetSatNPlus

theorem induced {k r : Nat} (a b c u v : FSet k r) :
    IsNPlus a b c u v ↔
      ltSet a u ∧ ltSet b u ∧ ltSet c u ∧ ltSet c v ∧ incomp u v ∧
      ¬ sub a v ∧ ¬ sub b v ∧ incomp a b ∧ incomp a c ∧ incomp b c := Iff.rfl

theorem intersection {k : Nat} {p q : Fin 3} (hpq : p ≠ q) (i j : Fin k) :
    ∃ row col : Fin k, blkIdx p row col = i ∧ blkIdx q row col = j :=
  blocks_intersect hpq i j

theorem separation {k r : Nat} (hk : k > 0) {p q : Fin 3} (hpq : p ≠ q)
    {L U L' U' : Fin k → (Fin r → Prop) → Prop} {A B : FSet k r}
    (hA : InFp hk p L U A) (hB : InFp hk q L' U' B) :
    ¬ sub A B :=
  cross_partition_not_sub hk hpq hA hB

theorem generalSize (k r a b c d e f : Nat)
    (hr : r ≤ 2 * k) (h0 : a + 2 * b = r) (h1 : c + 2 * d = r) (h2 : e + 2 * f = r) :
    6 * k + 8 + (2 * a + 5 * b) + (2 * c + 5 * d) + (2 * e + 5 * f) ≤ 21 * k + 8 :=
  family_size_le_21k_add_8 k r a b c d e f hr h0 h1 h2

theorem noDoublesSize (k r : Nat) (hr : r ≤ k) :
    6 * k + 8 + 6 * r ≤ 12 * k + 8 :=
  family_size_le_12k_add_8 k r hr

end StatementLocks
