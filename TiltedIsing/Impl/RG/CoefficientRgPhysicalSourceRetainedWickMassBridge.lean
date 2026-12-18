-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceContractedHistoryPhysicalMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryPhysicalMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryContracted
import Mathlib.Tactic

/-! # Masses of the signed one-retained Wick coefficients -/

public section

namespace TiltedIsing.Impl.RG

/-- The full-position contracted and sampled mass bounds supply absolute
summability of the two signed coefficients used to build the one-retained
lattice kernel. The sampling site can be grouped with either the history
or the occurrence positions. The endpoint product, the single inverse
area and any unit Wick sign are those of the original history
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_signedPhysicalMass_of_masses
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (g : JetKernelOneStepPairingData p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (first second contracted : Fin (q + q + n)) (slot : Fin n) (κ s : ℝ)
    (hpair : ∃ i : Fin q,
      (first = sourceBlackBlock q n i ∧ second = sourceRetainedBlock q n slot ∧
        contracted = sourceBlackBlock q n i) ∨
      (first = sourceRetainedBlock q n slot ∧ second = sourceWhiteBlock q n i ∧
        contracted = sourceWhiteBlock q n i))
    (cutoff : (ℤ × ℤ) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) :
    let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) first
    let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) second
    let sites (z : Z) := fun l : Fin n => (z (sourceRetainedBlock q n l)).2
    let weight (y : Fin n → ℤ × ℤ) := jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) y)
    let contractedMass (u : Z × H) :=
      (s ^ 2)⁻¹ * (weight (sites u.1) *
        ‖sourceRGContractedHistoryDifference g a u.2 u.1 black white 0‖) *
        ‖jetKernelOneStepInputProduct a K u.1‖
    let sampledMass (u : (Z × (ℤ × ℤ)) × H) :=
      let sample := sourceRGRetainedHistorySample g a u.2 cutoff κ s u.1.1 contracted slot 0 u.1.2
      (s ^ 2)⁻¹ * sample.1 * ‖sample.2‖ * ‖jetKernelOneStepInputProduct a K u.1.1‖
    ∀ (sign : H → ℂ), (∀ h, ‖sign h‖ = 1) →
    let value (u : Z × H) (z : Z) :=
      sign u.2 * (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a K u.1 *
        sourceShellHistoryValue u.2.1.val a.blackVertex a.whiteVertex u.2.2.val
          (fun k l => g.value (z (sourceBlackBlock q n k)) (z (sourceWhiteBlock q n l)))
    let center (z : Z) := Function.update z contracted ((z contracted).1, (0 : ℤ × ℤ))
    let A (u : Z × H) := weight (sites u.1) * ‖value u u.1 - value u (center u.1)‖
    let B (u : (Z × H) × (ℤ × ℤ)) :=
      weight (Function.update (sites u.1.1) slot u.2) *
        ‖value u.1 (center u.1.1) * (cutoff (sites u.1.1 slot - u.2) - cutoff (0 - u.2))‖
    Summable contractedMass → Summable sampledMass →
    (Summable A ∧ (∑' u, A u) = ∑' u, contractedMass u) ∧
      (Summable B ∧ (∑' u, B u) = ∑' u, sampledMass u) := by
  intro Z H black white sites weight contractedMass sampledMass sign hsign value center A B hA hB
  have hmove (z : Z) :
      sourceShellHistoryMoveSite (z ∘ sourceBlackBlock q n) black 0 =
        center z ∘ sourceBlackBlock q n ∧
      sourceShellHistoryMoveSite (z ∘ sourceWhiteBlock q n) white 0 =
        center z ∘ sourceWhiteBlock q n := by
    obtain ⟨i, hi | hi⟩ := hpair
    · obtain ⟨hf, hs, hc⟩ := hi
      simpa only [center, hc] using
        (sourceRGRetainedHistory_centeredBlocks_eq_singleMove z first second i slot 0).1 ⟨hf, hs⟩
    · obtain ⟨hf, hs, hc⟩ := hi
      simpa only [center, hc] using
        (sourceRGRetainedHistory_centeredBlocks_eq_singleMove z first second i slot 0).2 ⟨hf, hs⟩
  have hEqA (u : Z × H) : A u = contractedMass u := by
    dsimp only [A, value, contractedMass, sourceRGContractedHistoryDifference]
    rw [(hmove u.1).1, (hmove u.1).2, ← mul_sub]
    simp only [Function.comp_apply, norm_mul, hsign, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
    ac_rfl
  let e : (Z × H) × (ℤ × ℤ) ≃ (Z × (ℤ × ℤ)) × H :=
    { toFun := fun u => ((u.1.1, u.2), u.1.2)
      invFun := fun u => ((u.1.1, u.2), u.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hEqB (u : (Z × H) × (ℤ × ℤ)) : B u = sampledMass (e u) := by
    dsimp only [B, sampledMass, e, value, sourceRGRetainedHistorySample, weight, sites, center,
      Equiv.coe_fn_mk]
    simp only [norm_mul, hsign, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
    ac_rfl
  exact ⟨⟨hA.congr fun u => (hEqA u).symm, tsum_congr hEqA⟩,
    ⟨(e.summable_iff.mpr hB).congr fun u => (hEqB u).symm,
      (tsum_congr hEqB).trans (e.tsum_eq sampledMass)⟩⟩

/-- In the two-contracted sector the full-position mass is the absolute
mass of the signed difference at the original retained sites. Moving the
black occurrence leaves the white array fixed, and conversely, so no
sampled term is needed (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGContractedHistory_signedPhysicalMass_of_mass
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (g : JetKernelOneStepPairingData p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (i l : Fin q) (κ s : ℝ)
    (K : (v : Fin (r + 1)) → (Fin (a.words v).length → JetLeg) →
      (Fin (a.words v).length → ℤ × ℤ) → ℂ) :
    let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let first := sourceBlackBlock q n i
    let second := sourceWhiteBlock q n l
    let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) first
    let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) second
    let weight (z : Z) :=
      jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) (fun v => (z (sourceRetainedBlock q n v)).2))
    let mass (u : Z × H) :=
      (s ^ 2)⁻¹ * (weight u.1 * ‖sourceRGContractedHistoryDifference g a u.2 u.1 black white 0‖) *
        ‖jetKernelOneStepInputProduct a K u.1‖
    ∀ (sign : H → ℂ), (∀ h, ‖sign h‖ = 1) →
    let value (u : Z × H) (z : Z) :=
      sign u.2 * (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a K u.1 *
        sourceShellHistoryValue u.2.1.val a.blackVertex a.whiteVertex u.2.2.val
          (fun k v => g.value (z (sourceBlackBlock q n k)) (z (sourceWhiteBlock q n v)))
    let moved (z : Z) := Function.update z first ((z first).1, (0 : ℤ × ℤ))
    let centered (z : Z) := Function.update (moved z) second ((moved z second).1, (0 : ℤ × ℤ))
    let A (u : Z × H) := weight u.1 * ‖value u u.1 - value u (centered u.1)‖
    Summable mass → Summable A ∧ (∑' u, A u) = ∑' u, mass u := by
  intro Z H first second black white weight mass sign hsign value moved centered A h
  have hdisjoint (v w : Fin q) : sourceBlackBlock q n v ≠ sourceWhiteBlock q n w := by
    intro hEq
    have hv : v.val = q + w.val := congrArg Fin.val hEq
    have := v.isLt
    omega
  have hnoneB : sourceRGOccurrenceInBlock (sourceBlackBlock q n) second = none := by
    rw [sourceRGOccurrenceInBlock, dite_eq_right]
    exact fun ⟨v, hv⟩ => hdisjoint v l hv
  have hnoneW : sourceRGOccurrenceInBlock (sourceWhiteBlock q n) first = none := by
    rw [sourceRGOccurrenceInBlock, dite_eq_right]
    exact fun ⟨v, hv⟩ => hdisjoint i v hv.symm
  have hmove (z : Z) :
      centered z ∘ sourceBlackBlock q n = sourceShellHistoryMoveSite (z ∘ sourceBlackBlock q n) black 0 ∧
      centered z ∘ sourceWhiteBlock q n = sourceShellHistoryMoveSite (z ∘ sourceWhiteBlock q n) white 0 := by
    constructor
    · simpa only [hnoneB, sourceShellHistoryMoveSite, Option.elim_none, centered, moved, black] using
        sourceRGCenterPair_comp_block (sourceBlackBlock q n) z first second 0
    · simpa only [hnoneW, sourceShellHistoryMoveSite, Option.elim_none, centered, moved, white] using
        sourceRGCenterPair_comp_block (sourceWhiteBlock q n) z first second 0
  have hEq (u : Z × H) : A u = mass u := by
    dsimp only [A, value, mass, sourceRGContractedHistoryDifference]
    rw [← (hmove u.1).1, ← (hmove u.1).2, ← mul_sub]
    simp only [Function.comp_apply, norm_mul, hsign, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
    ac_rfl
  exact ⟨h.congr fun u => (hEq u).symm, tsum_congr hEq⟩

end TiltedIsing.Impl.RG
