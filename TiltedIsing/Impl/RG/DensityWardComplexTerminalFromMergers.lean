-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRowFamily
public import TiltedIsing.Impl.Reference.NativeLagRows
import Mathlib.Tactic

@[expose] public section

open Filter Metric
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

noncomputable section

variable (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)

/-- False selects the absorbed shell, true the full retained integral. -/
def complexWardRead (b : Bool) (j : ℕ) (x y z : Field D L) : Field D L :=
  if b then
    (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L j)
      (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g j L) (x, y, z)).mixedLog
  else (packet7C3WardAbsorbedWeight D g L j (x, y, z)).mixedLog

private theorem complexWardRead_split (b : Bool) (j : ℕ) (x y z w : Field D L) :
    complexWardRead D g L b j x y (z + w) =
      complexWardRead D g L b j 0 0 z + complexWardRead D g L b j x y w := by
  cases b <;>
    simp only [complexWardRead, Bool.false_eq_true, ite_false, ite_true, packet7C3WardAbsorbedWeight,
      packet7C3IntegrateMarks, Packet7C3MarkedWeight.mixedLog, map_zero, map_add,
      mul_zero, add_zero, sub_zero, mul_add] <;> abel

/-- The mixed coefficient passed to the next scale. -/
def complexWardAdvance (j : ℕ) (x y z : Field D L) : Field D L :=
  let u := complexWardRead D g L false j x y z
  u - algebraMap ℂ (Field D L) (scalarPart u)

private theorem complexWardAdvance_split (j : ℕ) (x y z w : Field D L) :
    complexWardAdvance D g L j x y (z + w) =
      complexWardAdvance D g L j 0 0 z + complexWardAdvance D g L j x y w := by
  simp only [complexWardAdvance, complexWardRead_split D g L false j x y z w, map_add]
  abel

/-- Propagate only the already joined mark through n more shells. -/
def complexWardStem (b : Bool) : ℕ → ℕ → Field D L → ℂ
  | 0, j, z => scalarPart (complexWardRead D g L b j 0 0 z)
  | n + 1, j, z => complexWardStem b n (j + 1) (complexWardAdvance D g L j 0 0 z)

private theorem complexWardStem_add (b : Bool) (n j : ℕ) (z w : Field D L) :
    complexWardStem D g L b n j (z + w) = complexWardStem D g L b n j z + complexWardStem D g L b n j w := by
  induction n generalizing j z w with
  | zero => rw [complexWardStem, complexWardRead_split, map_add, complexWardStem, complexWardStem]
  | succ n ih => rw [complexWardStem, complexWardAdvance_split, ih, complexWardStem, complexWardStem]

/-- Once both labels have joined, the complex advance is the native
single-insertion transfer on their mixed word. -/
theorem complexWardAdvance_zero_left_right (j : ℕ) (x : Field D L) :
    complexWardAdvance D g L j 0 0 x = nativeReceivingTransfer D g L j x := by
  simp only [complexWardAdvance, complexWardRead, Bool.false_eq_true, ite_false,
    packet7C3WardAbsorbedWeight, packet7C3IntegrateMarks, Packet7C3MarkedWeight.mixedLog,
    map_zero, mul_zero, add_zero, sub_zero, nativeReceivingTransfer, nativeSourceTransfer,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    logInsertionLinear_apply, gmt20NativeLogInsertion]

/-- The complex stem reads the same native propagation from its birth
shell to the requested stop. -/
theorem complexWardStem_eq_evolution (b : Bool) (n k : ℕ) (x : Field D L) :
    complexWardStem D g L b n k x = scalarPart (complexWardRead D g L b (k+n) 0 0
      (sourceRemainderEvolution (nativeReceivingTransfer D g L) k (k+n) x)) := by
  let R := nativeReceivingTransfer D g L
  let z j := sourceRemainderEvolution R k j x
  have step (j) (hj : k ≤ j) : complexWardAdvance D g L j 0 0 (z j) = z (j+1) := by
    rw [complexWardAdvance_zero_left_right]
    simp only [z, sourceRemainderEvolution, ite_eq_left hj, LinearMap.comp_apply, R]
  have aux (l j : ℕ) (hj : k ≤ j) :
      complexWardStem D g L b l j (z j) =
        scalarPart (complexWardRead D g L b (j+l) 0 0 (z (j+l))) := by
    induction l generalizing j with
    | zero => rw [complexWardStem, Nat.add_zero]
    | succ l ih =>
      rw [complexWardStem, step j hj, ih (j+1) (by omega), show j+1+l = j+(l+1) by omega]
  have hz : z k = x := by
    simp only [z, sourceRemainderEvolution_self, LinearMap.id_apply]
  exact (congrArg (complexWardStem D g L b n k) hz.symm).trans (aux n k le_rfl)

/-- Only the stems ending at H enter this bound. -/
private theorem complexWard_atStop_of_mergers (A : ℕ → Marks D L) (B : ℝ) (H : ℕ) (b : Bool)
    (hNext : ∀ j, (A (j + 1)).2.2 =
      complexWardAdvance D g L j (A j).1 (A j).2.1 (A j).2.2)
    (hUV : ‖complexWardStem D g L b H 0 (A 0).2.2‖ ≤ B * q ^ H)
    (hJoin : ∀ j n, j + 1 + n = H →
      ‖complexWardStem D g L b n (j + 1) (complexWardAdvance D g L j (A j).1 (A j).2.1 0)‖ ≤
        B * q ^ (2 * j) * q ^ n)
    (hNow : ‖scalarPart (complexWardRead D g L b H (A H).1 (A H).2.1 0)‖ ≤ B * q ^ (2 * H)) :
    ‖scalarPart (complexWardRead D g L b H (A H).1 (A H).2.1 (A H).2.2)‖ ≤
      envelope B H + B * q ^ (2 * H) := by
  have carry (k n : ℕ) (hk : k + n = H) :
      ‖complexWardStem D g L b n k (A k).2.2‖ ≤ envelope B k * q ^ n := by
    induction k generalizing n with
    | zero =>
      rw [Nat.zero_add] at hk
      rw [hk, envelope]
      exact hUV
    | succ k ih =>
      have hp := ih (n + 1) (by omega)
      rw [complexWardStem] at hp
      have he := complexWardAdvance_split D g L k (A k).1 (A k).2.1 (A k).2.2 0
      rw [add_zero] at he
      rw [hNext k, he, complexWardStem_add]
      exact (norm_add_le _ _).trans ((add_le_add hp (hJoin k n hk)).trans_eq
        (by rw [pow_succ, envelope]; ring))
  have hm := carry H 0 (by simp)
  rw [complexWardStem, pow_zero, mul_one] at hm
  have he := complexWardRead_split D g L b H (A H).1 (A H).2.1 (A H).2.2 0
  rw [add_zero] at he
  rw [he, map_add]
  exact (norm_add_le _ _).trans (add_le_add hm hNow)

/-- The complex half-rate terminal bound follows from the UV stem, earlier
joins ending at the stop, and the instantaneous merger. A single bound on
those reads gives a single terminal constant throughout the disc. -/
theorem testedWardComplexTerminal_halfRate_of_fixedMergers
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : ℝ → (ℤ × ℤ) → ℂ)
    (r B : ℝ) (hB : 0 ≤ B) :
    let A (g : ℂ) (L : ℝ) := packet7C3WardAbsorbedMarks D g L ω₁ ω₂ (a₁ L) (a₂ L)
    (∀ H : ℕ, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r,
      ‖complexWardStem D g L true H 0 (A g L 0).2.2‖ ≤ B * q ^ H ∧
      (∀ j n, j + 1 + n = H →
        ‖complexWardStem D g L true n (j + 1)
          (complexWardAdvance D g L j (A g L j).1 (A g L j).2.1 0)‖ ≤
            B * q ^ (2 * j) * q ^ n) ∧
      ‖scalarPart (complexWardRead D g L true H (A g L H).1 (A g L H).2.1 0)‖ ≤
        B * q ^ (2 * H)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r,
      ‖packet7C3WardTestedTerminalScalar D g L ω₁ ω₂ (a₁ L) (a₂ L) H‖ ≤ C * q ^ H := by
  intro A h
  obtain ⟨C, hC, hc⟩ := packet8Ward_twoLabelMerger_spatialReadout_le
    (J := 1) (c := 1) (distance := 0) hB zero_le_one zero_lt_one le_rfl
    (envelope B) (fun j => envelope B j + B * q ^ (2 * j))
    (by simp [envelope]) (fun j => by simp [envelope, q]) (fun j => by simp [q])
  refine ⟨C, hC, fun H => ?_⟩
  filter_upwards [h H] with L hL
  intro g hg
  have hAt := hL g hg
  have ha := complexWard_atStop_of_mergers D g L (A g L) B H true (fun j => by
    dsimp only [A]
    rw [packet7C3WardAbsorbedMarks]
    rfl) hAt.1 hAt.2.1 hAt.2.2
  have hb : envelope B H + B * q ^ (2 * H) ≤ C * q ^ H := by
    simpa [q] using hc H
  exact ha.trans hb

end

end TiltedIsing.Impl.RG.Weak51.WardMerger
