/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Modified 2026 by André Röhrig for the 218-position construction.
Further modified 2026 by Max Petersen: row-three top shift set to zero;
see NOTICE.
Modified 2026: the inserted degree-zero control term is removed; the row-two
degree-zero entry is now the design's own term and the label statistic is the
Frobenius-twisted coordinate `ψ`. -/
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CompositeDeterminant
import Submission.EncodingIdentity

namespace Heilbronn.Encoding

/-- The zeroth power-basis coordinate, denoted `φ(ξ)` in Giraudin's
control-column formula. -/
noncomputable def galoisField3Phi (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) : ZMod p :=
  (galoisField3Basis p).repr x 0

/-- The label statistic actually read off by the degree-zero column, namely
`φ` precomposed with the bijection `ξ ↦ ξ^(-q²)` of the nonzero labels
(inversion followed by the square of the Frobenius). It is extended by
`ψ(0) = 0`. -/
noncomputable def galoisField3Psi (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) : ZMod p :=
  galoisField3Phi p (x⁻¹ ^ (Nat.card (ZMod p) ^ 2))

/-- The 180-position residue column at degree zero. Every top shift is zero,
so each row contributes exactly one term: the row-one entry is `Nm(ξ)²`, the
row-two entry is the design's own word `(2,2,1)` with sign `6`, and the
row-three entry is the single trace term at trace index `4` (with its sign
`-1`). Only the first two rows are used to force the label statistics to
agree. -/
noncomputable def galoisField3ZeroPositionEntry (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (i : Fin 3) : ZMod p :=
  if i = 0 then Algebra.norm (ZMod p) x ^ 2 else
  if i = 1 then 6 * (galoisField3Psi p x * Algebra.norm (ZMod p) x ^ 2) else
    -Algebra.trace (ZMod p) (GaloisField p 3)
      ((galoisField3PowerBasis p).gen ^ 4 *
        x ^ (2 + 2 * Nat.card (ZMod p)))

/-- The first entry is the actual coordinate of the top-label digit power. -/
theorem galoisField3_zero_entry_is_source_coordinate (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) :
    galoisField3ZeroPositionEntry p x 0 =
      (galoisField3Basis p).repr
        (x ^ (2 + 2 * Nat.card (ZMod p) + 2 * Nat.card (ZMod p) ^ 2)) 0 := by
  simpa [galoisField3ZeroPositionEntry, Nat.card_zmod] using
    (galoisField3_top_digit_coordinate_zero p x).symm

/-- Assemble the three source zero-position entries into a matrix. -/
noncomputable def galoisField3ZeroPositionMatrix (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  fun i j => galoisField3ZeroPositionEntry p (x j) i

/-- Nonzero labels have nonzero squared field norm. -/
theorem galoisField3_nonzero_norm_sq (p : ℕ) [Fact p.Prime]
    {x : GaloisField p 3} (hx : x ≠ 0) :
    Algebra.norm (ZMod p) x ^ 2 ≠ 0 :=
  pow_ne_zero 2 (Algebra.norm_ne_zero_iff.mpr hx)

/-- The row-two degree-zero sign `6` is invertible for every prime at least
five, which is the standing hypothesis of the construction. -/
theorem zmod_six_ne_zero_of_five_le (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) : (6 : ZMod p) ≠ 0 := by
  intro hz
  have hd : p ∣ 6 := by
    have := (ZMod.natCast_eq_zero_iff 6 p).mp (by exact_mod_cast hz)
    exact this
  have hd' : p ∣ 2 * 3 := by
    simpa only [show 2 * 3 = (6 : ℕ) by norm_num] using hd
  have hpP : Nat.Prime p := Fact.out
  rcases hpP.dvd_mul.mp hd' with hp2 | hp3
  · have hple : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    omega
  · have hple : p ≤ 3 := Nat.le_of_dvd (by decide) hp3
    omega

/-- A rank-one zero-position matrix with nonzero first-row entries forces
all its label statistics to agree. -/
theorem galoisField3_zero_position_rank_one_psi_eq (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (h6 : (6 : ZMod p) ≠ 0)
    (hq : ∀ j, Algebra.norm (ZMod p) (x j) ^ 2 ≠ 0)
    (hminor : ∀ a b : Fin 3,
      galoisField3ZeroPositionMatrix p x 0 a *
        galoisField3ZeroPositionMatrix p x 1 b =
      galoisField3ZeroPositionMatrix p x 0 b *
        galoisField3ZeroPositionMatrix p x 1 a) :
    ∀ a b : Fin 3, galoisField3Psi p (x a) = galoisField3Psi p (x b) := by
  intro a b
  have h := hminor a b
  simp only [galoisField3ZeroPositionMatrix, galoisField3ZeroPositionEntry] at h
  have hcancel :
      6 * (Algebra.norm (ZMod p) (x a) ^ 2 *
        Algebra.norm (ZMod p) (x b) ^ 2) * galoisField3Psi p (x b) =
      6 * (Algebra.norm (ZMod p) (x a) ^ 2 *
        Algebra.norm (ZMod p) (x b) ^ 2) * galoisField3Psi p (x a) := by
    calc
      _ = Algebra.norm (ZMod p) (x a) ^ 2 *
          (6 * (galoisField3Psi p (x b) * Algebra.norm (ZMod p) (x b) ^ 2)) := by ring
      _ = Algebra.norm (ZMod p) (x b) ^ 2 *
          (6 * (galoisField3Psi p (x a) * Algebra.norm (ZMod p) (x a) ^ 2)) := h
      _ = _ := by ring
  exact (mul_left_cancel₀
    (mul_ne_zero h6 (mul_ne_zero (hq a) (hq b))) hcancel).symm

theorem galoisField3_zero_position_rank_one_psi_eq_of_nonzero
    (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3)
    (h6 : (6 : ZMod p) ≠ 0) (hx : ∀ j, x j ≠ 0)
    (hminor : ∀ a b : Fin 3,
      galoisField3ZeroPositionMatrix p x 0 a *
        galoisField3ZeroPositionMatrix p x 1 b =
      galoisField3ZeroPositionMatrix p x 0 b *
        galoisField3ZeroPositionMatrix p x 1 a) :
    ∀ a b : Fin 3, galoisField3Psi p (x a) = galoisField3Psi p (x b) := by
  apply galoisField3_zero_position_rank_one_psi_eq p x h6 _ hminor
  intro j
  exact galoisField3_nonzero_norm_sq p (hx j)

end Heilbronn.Encoding

#print axioms Heilbronn.Encoding.galoisField3_zero_entry_is_source_coordinate
#print axioms Heilbronn.Encoding.galoisField3_zero_position_rank_one_psi_eq
#print axioms Heilbronn.Encoding.galoisField3_nonzero_norm_sq
#print axioms Heilbronn.Encoding.zmod_six_ne_zero_of_five_le
#print axioms Heilbronn.Encoding.galoisField3_zero_position_rank_one_psi_eq_of_nonzero
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
