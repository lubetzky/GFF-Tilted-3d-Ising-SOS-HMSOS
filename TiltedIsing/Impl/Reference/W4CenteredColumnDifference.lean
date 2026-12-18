-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnCenteredRows
import TiltedIsing.Impl.Reference.PositionShellGuardedLipschitz
import Mathlib.Tactic

/-! # Transfer of the marked shell Lipschitz bound to centred rows -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- When comparing two representations using the same actual insertion,
the outgoing subtraction cancels in the signed difference, including at
the Taylor atoms. The uncentred shell Lipschitz estimate therefore applies
to this difference without a probe estimate. -/
theorem nativePositionColumnRowsT_sub_eq_shellRowsT_withContacts_sub
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    (U V : NativePositionWords labels) (x : Alg (irDim (packet7InitialRadius D) L)) :
    nativePositionColumnRowsT labels D g w j L U x 1 -
        nativePositionColumnRowsT labels D g w j L V x 1 =
      nativePositionShellRowsT_withContacts labels D g j L U 1 -
        nativePositionShellRowsT_withContacts labels D g j L V 1 := by
  funext l
  cases l with
  | carry => rfl
  | wick => rfl
  | contact b =>
    simp only [Pi.sub_apply, nativePositionColumnRowsT_contact]
    let T := packet7InitialRadius D / 2 * L
    let R := ((2 : ℝ)^j)⁻¹
    let α (Y : NativePositionWords labels) :=
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
        (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
        (nativeDivisor D g j) (nativeDivisor D g (j+1)) Y 1 b
    let a := nativePositionColumnContactSubtraction D g w j L x 1 b
    let k := nativePositionKineticContacts D g (j+1) 1 b
    let p : (Fin ((nativePositionShellWordLabels labels nativePositionLocalWordLabels).degree 1
      (.contact b)) ⊕ Fin (1 : Fin 2).val) → ℝ × ℝ := 0
    change VectorMeasure.dirac p (α U - a) - VectorMeasure.dirac p (α V - a) =
      VectorMeasure.dirac p (α U - k) - VectorMeasure.dirac p (α V - k)
    have hSub (z y : ℂ) :
        VectorMeasure.dirac p z - VectorMeasure.dirac p y = VectorMeasure.dirac p (z - y) := by
      ext E hE
      by_cases h : p ∈ E
      · rw [VectorMeasure.sub_apply, VectorMeasure.dirac_apply_of_mem hE h,
          VectorMeasure.dirac_apply_of_mem hE h, VectorMeasure.dirac_apply_of_mem hE h]
      · rw [VectorMeasure.sub_apply, VectorMeasure.dirac_apply_of_notMem h,
          VectorMeasure.dirac_apply_of_notMem h, VectorMeasure.dirac_apply_of_notMem h, sub_zero]
    rw [hSub (α U - a) (α V - a), hSub (α U - k) (α V - k),
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

/-- The torus shell Lipschitz bound also controls the centred column
difference. Both sides use the same outgoing subtraction from the actual
insertion, so the signed estimate includes every contact atom. -/
theorem selectedPositionCenteredColumn_lipschitz_of_planeActivity_and_comparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := packet7InitialRadius D / 2 * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
      ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 → ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 17/16 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      ∀ (U : ∀ L, NativePositionPeriodWords labels (T L) κ ρ R)
        (plane : NativePositionPlaneWords labels κ ρ R) (hκ : 0 ≤ κ),
      (nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) (plane 0).val).toReal < 1/(4*θ) →
      let V (L : ℝ) := nativePositionPlaneWordsAtPeriod labels (T L) κ ρ R hκ plane
      let Δ (L : ℝ) (m : Fin 2) := nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m - V L m)
      Tendsto (fun L => ∑ m, Δ L m) atTop (𝓝 0) →
      ∀ x : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L),
      ∃ K : ℝ, ∀ᶠ L in atTop, ∃ hL : 0 < L,
        haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
        haveI : Fact (0 < R * T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        haveI : Fact (0 < (R/2) * T L) :=
          ⟨mul_pos (half_pos (inv_pos.mpr (pow_pos zero_lt_two _))) Fact.out⟩
        let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
        let rows (Y : NativePositionPeriodWords labels (T L) κ ρ R) :=
          nativePositionColumnRowsT labels D g w j L (fun m => (Y m).val) (x L)
        nativeJetFamilyMass (new.degree 1) (T L) κ ρ (R/2) (R/2) (new.directions 1)
          (rows (U L) 1 - rows (V L) 1) ≤ ENNReal.ofReal (K * ∑ m, Δ L m) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ :=
    selectedPositionTorusShell_lipschitz_of_planeActivity_and_comparison P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g w j D R T hz hζ hin hout κ ρ hκ hcap hρ I labels hDirs U plane hκ₀' hActivity
    V Δ hCompare x
  have hT : 0 < packet7InitialRadius D / 2 := half_pos (packet7InitialRadius_pos D)
  obtain ⟨K, hK⟩ := hStep i g j hT hz hζ hin hout κ ρ hκ hcap hρ labels hDirs
    U plane hκ₀' hActivity hCompare
  refine ⟨K, hK.mono ?_⟩
  rintro L ⟨hL, hFinite, hSum⟩
  refine ⟨hL, ?_⟩
  letI : Fact (0 < T L) := ⟨mul_pos hT hL⟩
  letI : Fact (0 < R * T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
  letI : Fact (0 < (R/2) * T L) :=
    ⟨mul_pos (half_pos (inv_pos.mpr (pow_pos zero_lt_two _))) Fact.out⟩
  let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
  let rows (Y : NativePositionPeriodWords labels (T L) κ ρ R) :=
    nativePositionShellRowsT_withContacts labels D g j L (fun m => (Y m).val)
  let mass (m : Fin 2) := nativeJetFamilyMass (new.degree m) (T L) κ ρ (R/2) (R/2)
    (new.directions m) (rows (U L) m - rows (V L) m)
  change (∀ m, mass m < ⊤) at hFinite
  change (∑ m, (mass m).toReal) ≤ K * ∑ m, Δ L m at hSum
  dsimp only
  rw [nativePositionColumnRowsT_sub_eq_shellRowsT_withContacts_sub]
  change mass 1 ≤ _
  rw [← ENNReal.ofReal_toReal (hFinite 1).ne]
  apply ENNReal.ofReal_le_ofReal
  exact (Finset.single_le_sum (f := fun m => (mass m).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (1 : Fin 2))).trans hSum

end TiltedIsing.Impl.Reference.Packet7R1
