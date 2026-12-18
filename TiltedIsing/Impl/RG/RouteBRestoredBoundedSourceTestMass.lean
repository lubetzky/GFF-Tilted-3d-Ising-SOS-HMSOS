-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate

/-! # Tested scalar summability below the receiver's source bound -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference Packet7R1

/-- The prepared slices of one localized receiver also price the tested
occurrences at each positive source order below its chosen bound. -/
theorem routeB_receiverTestedMass_of_boundedLocalized
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ K cap : ℝ, 0 < K ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j M m : ℕ)
      (κ A C : ℝ) (T Uord : State),
      let D := packet7C3SelectedChart P i
      m + 1 ≤ M → 0 ≤ κ → κ ≤ cap → 0 < A → 32 * Real.sqrt (384 / Real.pi^2) ≤ A →
      0 ≤ C → K * (2 * (C * ‖g‖)) < 1 →
      RouteBReceiverLocalizedAt D g κ (2*A) C M T Uord j →
      ∀ (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+),
        Summable (fun s => ‖routeBTestedPlaneOccurrence D g j
          (routeBReceiverAlternated (prepared D g j (T j))) a k s‖) := by
  obtain ⟨K,cap,hK,hCap,hTest⟩ := packet9RouteBReferencePlaneTest_of_preparedSlices P
  refine ⟨K,cap,hK,hCap,?_⟩
  intro i g j M m κ A C T Uord D hM hκ hκcap hA hWide hC hSmall hLocalized a k
  let B := prepared D g j (T j)
  let total (n : ℕ) :=
    ∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
      boundedSourceInputActivity M κ (2*A) 1 j B ⟨f,n,p⟩
  let price (n : ℕ) := (total n).toReal
  have hFinite (n : ℕ) (hn : n ≤ M) : total n ≠ ⊤ :=
    (hLocalized.2.2.1 n hn).ne
  have hOrd : price 0 ≤ C * ‖g‖ := by
    have h : total 0 ≤ ENNReal.ofReal (C * ‖g‖) := hLocalized.2.1
    simpa only [price, ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg g))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hSlice (f n : ℕ) (hn : n ≤ m+1) :
      (∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
        boundedSourceInputActivity (m+1) κ (2*A) 1 j B ⟨f,n,p⟩) ≤ ENNReal.ofReal (price n) := by
    have hEntry (p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3)) :
        boundedSourceInputActivity (m+1) κ (2*A) 1 j B ⟨f,n,p⟩ =
          boundedSourceInputActivity M κ (2*A) 1 j B ⟨f,n,p⟩ := by
      simp only [boundedSourceInputActivity, hn, hn.trans hM, and_true]
    simp_rw [hEntry]
    rw [ENNReal.ofReal_toReal (hFinite n (hn.trans hM))]
    exact ENNReal.le_tsum (f := fun k =>
      ∑' p : (Fin k → SelectedPlaneLeg) × (Fin n → Fin 3),
        boundedSourceInputActivity M κ (2*A) 1 j B ⟨k,n,p⟩) f
  exact (hTest i g j m κ A B a k hκ hκcap hA hWide hLocalized.1 price
    (fun _ => ENNReal.toReal_nonneg) ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hOrd (by norm_num)) hK.le).trans_lt hSmall) hSlice).2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
