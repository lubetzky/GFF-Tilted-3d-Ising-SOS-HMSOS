-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.WardFixedTestMergerBounds
import Mathlib.Tactic

@[expose] public section

open Filter
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

noncomputable section

variable (D : AdaptedInfraredCutoffData) (g L : ℝ)

abbrev Field (D : AdaptedInfraredCutoffData) (L : ℝ) :=
  Alg (irDim (packet7InitialRadius D) L)

abbrev Marks (D : AdaptedInfraredCutoffData) (L : ℝ) :=
  Field D L × Field D L × Field D L

/-- False selects the absorbed shell, true the full retained integral. -/
def read (b : Bool) (j : ℕ) (x y z : Field D L) : Field D L :=
  if b then
    (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L j)
      (packet7C3Ordinary D g j L) (x, y, z)).mixedLog
  else (packet7C3WardAbsorbedWeight D (g : ℂ) L j (x, y, z)).mixedLog

theorem split (b : Bool) (j : ℕ) (x y z w : Field D L) :
    read D g L b j x y (z + w) =
      read D g L b j 0 0 z + read D g L b j x y w := by
  cases b <;>
    simp only [read, Bool.false_eq_true, ite_false, ite_true, packet7C3WardAbsorbedWeight,
      packet7C3IntegrateMarks, Packet7C3MarkedWeight.mixedLog, map_zero, map_add,
      mul_zero, add_zero, sub_zero, mul_add] <;> abel

/-- The mixed coefficient passed to the next scale. -/
def advance (j : ℕ) (x y z : Field D L) : Field D L :=
  let u := read D g L false j x y z
  u - algebraMap ℂ (Field D L) (scalarPart u)

theorem advance_split (j : ℕ) (x y z w : Field D L) :
    advance D g L j x y (z + w) =
      advance D g L j 0 0 z + advance D g L j x y w := by
  simp only [advance, split D g L false j x y z w, map_add]
  abel

/-- Propagate only the already joined mark through n more shells. -/
def stem (b : Bool) : ℕ → ℕ → Field D L → ℂ
  | 0, j, z => scalarPart (read D g L b j 0 0 z)
  | n + 1, j, z => stem b n (j + 1) (advance D g L j 0 0 z)

theorem stem_add (b : Bool) (n j : ℕ) (z w : Field D L) :
    stem D g L b n j (z + w) = stem D g L b n j z + stem D g L b n j w := by
  induction n generalizing j z w with
  | zero => rw [stem, split, map_add, stem, stem]
  | succ n ih => rw [stem, advance_split, ih, stem, stem]

def cost (j : ℕ) (A : Marks D L) (b : Bool) : ℝ :=
  ‖scalarPart (read D g L b j 0 0 A.2.2)‖ +
    ‖scalarPart (read D g L b j A.1 A.2.1 0)‖

/-- Share the connected majorant equally between the two orders. -/
def row (j : ℕ) (A : Marks D L) (S : Finset (Fin 2)) : ℝ :=
  if S.card = 1 then max (cost D g L j A false) (cost D g L j A true) / 2 else 0

theorem dominates (j : ℕ) (A : Marks D L) (b : Bool) :
    ‖scalarPart (read D g L b j A.1 A.2.1 A.2.2)‖ ≤
      ∑ S : Finset (Fin 2), row D g L j A S := by
  have h := split D g L b j A.1 A.2.1 A.2.2 0
  rw [add_zero] at h
  rw [h, map_add]
  refine (norm_add_le _ _).trans ?_
  have he : row D g L j A ∅ = 0 := by simp [row]
  have hf : row D g L j A Finset.univ = 0 := by simp [row]
  rw [referenceUV_sum_twoSourceSingletons _ he hf]
  simp only [row, Finset.card_singleton, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  change cost D g L j A b ≤ _
  have hm : cost D g L j A b ≤ max (cost D g L j A false) (cost D g L j A true) := by
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine hm.trans_eq ?_
  norm_num [Nat.factorial]
  all_goals ring

def q : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))

/-- The largest discounted future response of the incoming mixed mark.
The estimates below establish boundedness before using the supremum. -/
def X (A : ℕ → Marks D L) (j : ℕ) : ℝ :=
  ⨆ p : ℕ × Bool, ‖stem D g L p.2 p.1 j (A j).2.2‖ / q ^ p.1

theorem control_of_stems (A : ℕ → Marks D L) (B : ℝ)
    (hNext : ∀ j, (A (j + 1)).2.2 =
      advance D g L j (A j).1 (A j).2.1 (A j).2.2)
    (hUV : ∀ n b, ‖stem D g L b n 0 (A 0).2.2‖ ≤ B * q ^ n)
    (hJoin : ∀ j n b,
      ‖stem D g L b n (j + 1) (advance D g L j (A j).1 (A j).2.1 0)‖ ≤
        B * q ^ (2 * j) * q ^ n) :
    X D g L A 0 ≤ B ∧
    (∀ j, X D g L A (j + 1) ≤ q * X D g L A j + B * q ^ (2 * j)) ∧
    ∀ j b, ‖scalarPart (read D g L b j 0 0 (A j).2.2)‖ ≤ X D g L A j := by
  have hq : 0 < q := two_rpow_neg_pos _
  let f (j n : ℕ) (b : Bool) := stem D g L b n j (A j).2.2
  have bound (j : ℕ) (C : ℝ) (hc : ∀ n b, ‖f j n b‖ ≤ C * q ^ n) :
      X D g L A j ≤ C ∧ ∀ n b, ‖f j n b‖ ≤ X D g L A j * q ^ n := by
    let r (p : ℕ × Bool) := ‖f j p.1 p.2‖ / q ^ p.1
    have hr (p) : r p ≤ C := (div_le_iff₀ (pow_pos hq _)).mpr (hc _ _)
    have hbd : BddAbove (Set.range r) := ⟨C, by rintro _ ⟨p,rfl⟩; exact hr p⟩
    exact ⟨ciSup_le hr, fun n b =>
      (div_le_iff₀ (pow_pos hq n)).mp (le_ciSup hbd (n,b))⟩
  have step (j : ℕ) (h : ∀ n b, ‖f j n b‖ ≤ X D g L A j * q ^ n) :
      ∀ n b, ‖f (j + 1) n b‖ ≤ (q * X D g L A j + B * q ^ (2 * j)) * q ^ n := by
    intro n b
    have he := advance_split D g L j (A j).1 (A j).2.1 (A j).2.2 0
    rw [add_zero] at he
    have hp := h (n + 1) b
    unfold f at hp ⊢
    rw [stem] at hp
    rw [hNext j, he, stem_add]
    exact (norm_add_le _ _).trans ((add_le_add hp (hJoin j n b)).trans_eq
      (by rw [pow_succ]; ring))
  have hall (j) : ∀ n b, ‖f j n b‖ ≤ X D g L A j * q ^ n := by
    induction j with
    | zero => exact (bound 0 B hUV).2
    | succ j ih => exact (bound _ _ (step j ih)).2
  refine ⟨(bound 0 B hUV).1, fun j => (bound _ _ (step j (hall j))).1, ?_⟩
  intro j b
  simpa only [f, stem, pow_zero, mul_one] using hall j 0 b

theorem block_of_current (j : ℕ) (A : Marks D L) (Y B : ℝ)
    (hOld : ∀ b, ‖scalarPart (read D g L b j 0 0 A.2.2)‖ ≤ Y)
    (hNow : ∀ b, ‖scalarPart (read D g L b j A.1 A.2.1 0)‖ ≤ B * q ^ (2 * j))
    (t : Equiv.Perm (Fin 2)) :
    row D g L j A {t.symm 0} ≤ (1 / 2 : ℝ) * Y + B * q ^ (2 * j) := by
  simp only [row, Finset.card_singleton, ite_true]
  have hc (b) : cost D g L j A b ≤ Y + B * q ^ (2 * j) := add_le_add (hOld b) (hNow b)
  have hm := max_le (hc false) (hc true)
  have hn := (norm_nonneg _).trans (hNow true)
  linarith only [hm, hn]

/-- The fixed-test input from estimates with the first merger specified. -/
theorem testedBounds_of_mergers (ω₁ ω₂ : ℤˣ)
    (a₁ a₂ : Set.Ici (1 : ℝ) → (ℤ × ℤ) → ℂ) (B : ℝ) (hB : 0 ≤ B) :
    let A (L : Set.Ici (1 : ℝ)) :=
      packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L)
    (∀ (L : Set.Ici (1 : ℝ)) n b, ‖stem D g L.val b n 0 (A L 0).2.2‖ ≤ B * q ^ n) →
    (∀ (L : Set.Ici (1 : ℝ)) j n b, ‖stem D g L.val b n (j + 1)
      (advance D g L.val j (A L j).1 (A L j).2.1 0)‖ ≤ B * q ^ (2 * j) * q ^ n) →
    (∀ (L : Set.Ici (1 : ℝ)) j b, ‖scalarPart (read D g L.val b j (A L j).1 (A L j).2.1 0)‖ ≤
      B * q ^ (2 * j)) →
    ∀ (N : Set.Ici (1 : ℝ) → ℕ), Tendsto N atTop atTop →
      ∃ B : ℝ, 0 ≤ B ∧
        (∀ᶠ L : Set.Ici (1 : ℝ) in atTop, ∀ j < N L,
          ‖packet7C3WardTestedShellScalar D (g : ℂ) L.val ω₁ ω₂
              (a₁ L) (a₂ L) j‖ ≤
            B * ∑ k ∈ Finset.range (j + 1),
              q ^ (j - k) * q ^ (2 * k)) ∧
        (∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
          ‖packet7C3WardTestedTerminalScalar D (g : ℂ) L.val ω₁ ω₂
              (a₁ L) (a₂ L) (N L)‖ ≤
            B * ∑ k ∈ Finset.range (N L + 1),
              q ^ (N L - k) * q ^ (2 * k)) := by
  intro A hUV hJoin hNow
  have hc (L : Set.Ici (1 : ℝ)) :=
    control_of_stems D g L.val (A L) B (fun j => by
      dsimp only [A]
      rw [packet7C3WardAbsorbedMarks]
      rfl) (hUV L) (hJoin L)
  refine packet8Ward_testedBounds_of_fixedTestPrunedSourceTree D g ω₁ ω₂ a₁ a₂
    B (1 / 2) hB (by norm_num) (fun L => X D g L.val (A L))
    (fun L S j => row D g L.val j (A L j) S)
    (fun L j => by simp [row]) (fun L j => by simp [row])
    (fun L => (hc L).1) (fun L => (hc L).2.1) ?_ ?_ ?_
  · exact fun L t j => block_of_current D g L.val j (A L j) _ B
      ((hc L).2.2 j) (hNow L j) t
  · exact fun L j => dominates D g L.val j (A L j) false
  · exact fun L j => dominates D g L.val j (A L j) true

/-- A deterministic upper bound when only one observation time is available. -/
def envelope (B : ℝ) : ℕ → ℝ
  | 0 => B
  | j + 1 => q * envelope B j + B * q ^ (2 * j)

/-- Only the stems ending at H enter this bound. -/
theorem atStop_of_mergers (A : ℕ → Marks D L) (B : ℝ) (H : ℕ) (b : Bool)
    (hNext : ∀ j, (A (j + 1)).2.2 =
      advance D g L j (A j).1 (A j).2.1 (A j).2.2)
    (hUV : ‖stem D g L b H 0 (A 0).2.2‖ ≤ B * q ^ H)
    (hJoin : ∀ j n, j + 1 + n = H →
      ‖stem D g L b n (j + 1) (advance D g L j (A j).1 (A j).2.1 0)‖ ≤
        B * q ^ (2 * j) * q ^ n)
    (hNow : ‖scalarPart (read D g L b H (A H).1 (A H).2.1 0)‖ ≤ B * q ^ (2 * H)) :
    ‖scalarPart (read D g L b H (A H).1 (A H).2.1 (A H).2.2)‖ ≤
      envelope B H + B * q ^ (2 * H) := by
  have carry (k n : ℕ) (hk : k + n = H) :
      ‖stem D g L b n k (A k).2.2‖ ≤ envelope B k * q ^ n := by
    induction k generalizing n with
    | zero =>
      rw [Nat.zero_add] at hk
      rw [hk, envelope]
      exact hUV
    | succ k ih =>
      have hp := ih (n + 1) (by omega)
      rw [stem] at hp
      have he := advance_split D g L k (A k).1 (A k).2.1 (A k).2.2 0
      rw [add_zero] at he
      rw [hNext k, he, stem_add]
      exact (norm_add_le _ _).trans ((add_le_add hp (hJoin k n hk)).trans_eq
        (by rw [pow_succ, envelope]; ring))
  have hm := carry H 0 (by simp)
  rw [stem, pow_zero, mul_one] at hm
  have he := split D g L b H (A H).1 (A H).2.1 (A H).2.2 0
  rw [add_zero] at he
  rw [he, map_add]
  exact (norm_add_le _ _).trans (add_le_add hm hNow)

/-- The selected terminal needs only eventual estimates at each fixed stop. -/
theorem terminal_of_fixedMergers (ω₁ ω₂ : ℤˣ)
    (a₁ a₂ : Set.Ici (1 : ℝ) → (ℤ × ℤ) → ℂ) (B : ℝ) (hB : 0 ≤ B) :
    let A (L : Set.Ici (1 : ℝ)) :=
      packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L)
    (∀ H : ℕ, ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      ‖stem D g L.val true H 0 (A L 0).2.2‖ ≤ B * q ^ H ∧
      (∀ j n, j + 1 + n = H →
        ‖stem D g L.val true n (j + 1) (advance D g L.val j (A L j).1 (A L j).2.1 0)‖ ≤
          B * q ^ (2 * j) * q ^ n) ∧
      ‖scalarPart (read D g L.val true H (A L H).1 (A L H).2.1 0)‖ ≤ B * q ^ (2 * H)) →
    ∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ H, ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      ‖packet7C3WardTestedTerminalScalar D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) H‖ ≤
        C * r ^ H := by
  intro A h
  obtain ⟨C, _, hc⟩ := packet8Ward_twoLabelMerger_spatialReadout_le
    (J := 1) (c := 1) (distance := 0) hB zero_le_one zero_lt_one le_rfl
    (envelope B) (fun j => envelope B j + B * q ^ (2 * j))
    (by simp [envelope]) (fun j => by simp [envelope, q]) (fun j => by simp [q])
  refine ⟨C, q, (two_rpow_neg_pos (1 / 2)).le,
    two_rpow_neg_lt_one (by norm_num : (0 : ℝ) < 1 / 2), fun H => ?_⟩
  filter_upwards [h H] with L hL
  have ha := atStop_of_mergers D g L.val (A L) B H true (fun j => by
    dsimp only [A]
    rw [packet7C3WardAbsorbedMarks]
    rfl) hL.1 hL.2.1 hL.2.2
  have hb : envelope B H + B * q ^ (2 * H) ≤ C * q ^ H := by
    simpa [q] using hc H
  exact ha.trans hb

end

end TiltedIsing.Impl.RG.Weak51.WardMerger

end
