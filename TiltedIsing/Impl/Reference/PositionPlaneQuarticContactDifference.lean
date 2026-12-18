-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneQuarticSummable
import TiltedIsing.Impl.Reference.PositionPlaneQuarticDifference

/-! # Variation of the signed plane shell quartic -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem summable_weightedTuples
    {α : Type*} {β : α → Type*} {γ δ : ∀ a, β a → Type*}
    [∀ a b, Fintype (γ a b)] [∀ a b, Fintype (δ a b)]
    (e : ∀ a b, γ a b ≃ δ a b) (w : α → ℂ) (read : ∀ a b, δ a b → ℂ)
    (hs : Summable (fun x : Σ a, Σ b : β a, γ a b =>
      w x.1 * read x.1 x.2.1 (e x.1 x.2.1 x.2.2))) :
    Summable (fun x : Σ a, β a => w x.1 * ∑ k, read x.1 x.2 k) := by
  let f (x : Σ a, β a) (k : γ x.1 x.2) := w x.1 * read x.1 x.2 (e x.1 x.2 k)
  have hf : Summable (fun x : Σ x : (Σ a, β a), γ x.1 x.2 => f x.1 x.2) :=
    (Equiv.sigmaAssoc γ).summable_iff.mpr hs
  apply hf.sigma.congr
  rintro ⟨a, b⟩
  change (∑' k : γ a b, w a * read a b (e a b k)) = w a * ∑ k, read a b k
  rw [tsum_fintype, ← Finset.mul_sum, Equiv.sum_comp (e a b) (read a b)]

/-- The common-divisor raw quartic contact on the selected plane chart is
Lipschitz in the aligned signed incoming rows, uniformly in depth. -/
theorem selectedPositionPlaneQuarticContact_difference_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
        ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
        (∀ n l k, (labels.directions n l k).length ≤ 2) →
        ∀ (U V : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
          [∀ n l, IsFiniteMeasure (V n l).variation] (a A : ℝ),
          0 < a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
        let mass (Y : ∀ l : I 0, VectorMeasure ((Fin (labels.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
          nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) Y
        ENNReal.ofReal θ * (mass (U 0) + mass (V 0)) ≤ 1/2 →
        let contact (Y : NativePositionWords labels) :=
          nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
            nativePositionTrimGeometryP (nativeDivisor D g j) 1 Y 0 (.inr nativePositionLocalQuarticColors)
        ‖contact U - contact V‖ₑ ≤
          24 * ENNReal.ofReal ((a^4)⁻¹) * (ENNReal.ofReal N + 20) * mass (U 0 - V 0) := by
  obtain ⟨θ₁, Γ₁, N, κ₁, hθ₁, hΓ₁, hN, hκ₁, hDiff⟩ :=
    selectedPositionPlaneQuarticRows_difference_le P
  obtain ⟨θ₂, Γ₂, κ₂, _, _, hκ₂, hSum⟩ :=
    selectedPositionUndividedRows_quarticContact_summable P
  let θ := max θ₁ θ₂
  let Γ := max Γ₁ Γ₂
  refine ⟨θ, Γ, N, min κ₁ κ₂, hθ₁.trans_le (le_max_left ..),
    hΓ₁.trans (le_max_left ..), hN, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j D R hz κ hκ hcap I labels hDirs U V _ _ a A ha hA h1 h2 h3 mass hSmall contact
  let E := mass (U 0) + mass (V 0)
  have hSmall' (t : ℝ) (h : t ≤ θ) (m : ℝ≥0∞) (hm : m ≤ E) :
      ENNReal.ofReal t * m ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal h) hm).trans hSmall
  have hFin : E ≠ ⊤ := by
    intro h
    change ENNReal.ofReal θ * E ≤ 1/2 at hSmall
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hθ₁.trans_le (le_max_left ..))).ne'] at hSmall
    exact (not_le_of_gt (by norm_num : (1/2 : ℝ≥0∞) < ⊤)) hSmall
  have hReserve (G : ℝ) (h : G ≤ Γ) : a + 4 * Real.sqrt G ≤ A :=
    (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num : (0 : ℝ) ≤ 4)) a).trans h1
  have hSlots (n : Fin 2) (l : I n) : Nonempty (Fin (labels.degree n l) ⊕ Fin n.val) :=
    ⟨.inl ⟨0, labels.positive n l⟩⟩
  let row (Y : NativePositionWords labels) (x : Σ r, NativePositionShellTuple I 0 r) :=
    ((x.1+1 : ℕ) : ℂ)⁻¹ * ∑ k, nativePositionUndividedRowQuarticContactP labels D g j Y x.2 k
  have hRead (Y : NativePositionWords labels) [∀ n l, IsFiniteMeasure (Y n l).variation]
      (hY : mass (Y 0) ≤ E) : (∑' x, row Y x) = contact Y ∧ Summable (row Y) := by
    have hs := hSum i g j hz κ hκ (hcap.trans (min_le_right ..)) labels hDirs hSlots Y
      a A ha hA (hReserve Γ₂ (le_max_right ..)) h2 ((le_max_right ..).trans h3)
      (by exact ne_top_of_le_ne_top hFin hY) (by exact hSmall' θ₂ (le_max_right ..) _ hY)
    refine ⟨nativePositionPlaneQuarticSeries_eq_shellTaylorContacts_of_summable labels D g j Y
      hs.of_norm, ?_⟩
    let e (r : ℕ) (p : NativePositionShellTuple I 0 r) :=
      (nativePositionRetainedSubsetSlotsEquiv (fun k => labels.even _ (p k))
        (fun k => labels.colors _ (p k))).symm
    exact summable_weightedTuples e (fun r : ℕ => ((r+1 : ℕ) : ℂ)⁻¹)
      (fun _ p k => nativePositionUndividedRowQuarticContactP labels D g j Y p k) hs.of_norm
  obtain ⟨hU, hUS⟩ := hRead U le_self_add
  obtain ⟨hV, hVS⟩ := hRead V le_add_self
  rw [← hU, ← hV, ← hUS.tsum_sub hVS]
  exact enorm_tsum_le_tsum_enorm.trans (hDiff i g j hz κ hκ (hcap.trans (min_le_left ..))
    labels hDirs U V a A ha hA (hReserve Γ₁ (le_max_left ..)) h2 ((le_max_left ..).trans h3)
    (hSmall' θ₁ (le_max_left ..) _ le_rfl))

end TiltedIsing.Impl.Reference.Packet7R1
