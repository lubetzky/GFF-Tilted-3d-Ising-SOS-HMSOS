-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionRowContactLimit
import Mathlib.Tactic

/-! # Absolute summability of the individually signed plane kinetic rows -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On a guarded ordinary word family of finite activity, the plane kinetic
contacts sum absolutely jointly over orders, tuples and retained slots. -/
theorem selectedPositionUndividedRows_kineticContact_summable
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      (∀ n (l : I n), Nonempty (Fin (labels.degree n l) ⊕ Fin n.val)) →
      ∀ (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation] (a A : ℝ),
        0 < a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let eP (l : I 0) :=
        ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
          R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U 0 l).variation
      (∑' l, eP l) ≠ ⊤ → ENNReal.ofReal θ * (∑' l, eP l) ≤ 1/2 →
      let Retained (r : ℕ) (p : NativePositionShellTuple I 0 r) :=
        NativePositionRetainedSubset (fun i => labels.degree _ (p i)) (fun i => labels.colors _ (p i))
      let slots (r : ℕ) (p : NativePositionShellTuple I 0 r) :=
        nativePositionRetainedSubsetSlotsEquiv (fun i => labels.even _ (p i))
          (fun i => labels.colors _ (p i))
      Summable (fun y : Σ r, Σ p : NativePositionShellTuple I 0 r, Retained r p =>
        ‖((y.1+1 : ℕ) : ℂ)⁻¹ * nativePositionUndividedRowKineticContactP
          labels D g j U y.2.1 ((slots y.1 y.2.1).symm y.2.2)‖) := by
  classical
  obtain ⟨θ, Γ, N, κ₀, hθ, hΓ, _, hκ₀, H⟩ :=
    selectedPositionUndividedRowNorms_kineticContact_planeEnvelope P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I labels hDirs hSlots U _ a A ha hA h1 h2 h3 eP hfin hsmall Retained slots
  let Slots (x : Σ r, NativePositionShellTuple I 0 r) :=
        {k : ∀ l, Finset (Fin (labels.degree _ (x.2 l))) //
          0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (x.2 l)) k}
  obtain ⟨hRows, hEnv⟩ := H i g j hz κ hκ hcap labels hDirs hSlots U a A ha hA h1 h2 h3
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hσ := packet7InitialRadius_half_pos D
  have hWin0 (l : I 0) :
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U 0 l).variation) < ⊤ := by
    have hl : eP l ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hfin l
    have hc : ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
        R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    refine lt_top_iff_ne_top.mpr fun htop => hl ?_
    change _ * _ = ⊤
    rw [htop, ENNReal.mul_top hc]
  let l := comap Subtype.val atTop (α := {L : ℝ // 0 < L})
  have : l.NeBot := comap_val_atTop_neBot
  let Kc : ℝ≥0∞ := 72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)
  let price (n : Fin 2) (k : I n) :=
    ENNReal.ofReal (A^(labels.degree n k) * (Real.sqrt R)^(labels.degree n k) *
      R^(ordinaryJetOrder (labels.directions n k)) / R^2) *
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U n k).variation
  let env (x : Σ r, NativePositionShellTuple I 0 r) : ℝ≥0∞ :=
    if x.1 = 0 then ENNReal.ofReal N * (ENNReal.ofReal (R^2) * price _ (x.2 0))
    else ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ x.1 * ∏ k, price _ (x.2 k)
  have hMass : (∑' x, env x) ≤ ENNReal.ofReal (R^2) *
      (ENNReal.ofReal N * (∑' l, eP l) + 8 * ENNReal.ofReal θ * (∑' l, eP l) *
        (∑' l, eP l)) := hEnv hsmall
  have hBound (x : Σ r, NativePositionShellTuple I 0 r) :
      (∑ k : Slots x, ‖((x.1+1 : ℕ) : ℂ)⁻¹ *
          nativePositionUndividedRowKineticContactP labels D g j U x.2 k‖ₑ) ≤ Kc * env x := by
    apply le_of_tendsto (x := l) (f := fun L : {L : ℝ // 0 < L} =>
      haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) := ⟨mul_pos hσ L.2⟩
      haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.1)) :=
        ⟨mul_pos hR (mul_pos hσ L.2)⟩
      ∑ k : Slots x, ‖((x.1+1 : ℕ) : ℂ)⁻¹ *
        nativePositionUndividedRowKineticContact labels D g j L.1 U x.2 k‖ₑ) (b := Kc * env x)
    · refine tendsto_finsetSum _ fun k _ => ?_
      exact (continuous_enorm.continuousAt.tendsto).comp
        ((selectedPositionUndividedRow_kineticContact_tendsto P i g j hz labels hDirs hSlots U
          hκ.le x.2 (nativePositionTuple_wordMass_lt_top
            (fun n l => ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U n l).variation)
            hWin0 x.2) k).const_mul _)
    · refine Eventually.of_forall fun L => ?_
      exact @hRows L.1 L.2 ⟨mul_pos hσ L.2⟩ ⟨mul_pos hR (mul_pos hσ L.2)⟩
        ⟨mul_pos (half_pos hR) (mul_pos hσ L.2)⟩ x
  have hSummable : Summable (fun y : Σ x, Slots x =>
      ‖((y.1.1+1 : ℕ) : ℂ)⁻¹ * nativePositionUndividedRowKineticContactP
        labels D g j U y.1.2 y.2‖) := by
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    rw [ENNReal.tsum_sigma']
    simp only [tsum_fintype]
    refine ((ENNReal.tsum_le_tsum hBound).trans_lt ?_).ne
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top (by unfold Kc; finiteness) (hMass.trans_lt ?_)
    finiteness
  let E := (Equiv.sigmaAssoc Retained).symm.trans
    (Equiv.sigmaCongrRight fun x => (slots x.1 x.2).symm)
  exact E.summable_iff.mpr hSummable

end TiltedIsing.Impl.Reference.Packet7R1
