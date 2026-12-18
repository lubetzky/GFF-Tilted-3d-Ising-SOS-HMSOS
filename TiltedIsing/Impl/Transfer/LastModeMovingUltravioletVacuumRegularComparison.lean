-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletVacuumSlots
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPrincipal
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalBound
import TiltedIsing.Impl.RG.HmsosRgAssemblyCounts
import Mathlib.Tactic

/-! # Signed comparison of a regular moving vacuum contraction history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers
open scoped Classical

/-- The signed summand of a regular canonical vacuum forest differs from
its principal planar sum by the winding estimate with the actual input
coefficient and determinant factors. A tree on \(m+1\) nonempty
patterns leaves at least one residual pair. The upper bound on the
residual count comes from the full BBF slot count (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_regularHistory_le_of_matchedKernel_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    let Cg := 3 * (Cfast + 1)
    ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape} (hT : T ∈ A.tori)
      {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (p : Fin (m + 1) → FirstTreeCanonicalInput)
      (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)),
    (∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      2 * a ≤ C₁.rowExponent →
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let words := firstTreePatchWord n
    let role := firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel words j).2) Finset.univ
    let q := firstTreeRoleCount role .fastBlack
    let counts := lastMode_movingVacuum_fullChoice_roleCounts n
    let hbal := counts.1
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words) (firstTreeBalancedRoleEnum role hbal)
    let vacuum := cast (congrArg (fun t => GaussianOccurrenceFamily (Fin (m + 1)) (q + q + t))
      counts.2.1) f
    let rows i := firstTreePatchEnum n (firstTreePatchSlotIndex n (firstTreeRoleBlackSlot role hbal i))
    let columns j := firstTreePatchEnum n (firstTreePatchSlotIndex n (firstTreeRoleWhiteSlot role hbal j))
    let w := cut.cutoff.weights
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance ST F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
      (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q w y (p v)) /
        (K v).det)
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
      (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p v) /
        (selectedPatchMatrix (patch v) w).det)
    ∀ {d : ℕ} (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length),
      ContractionHistoryCompatible S.toList vacuum.blackVertex vacuum.whiteVertex h →
    ∀ (root : Fin (m + 1)) (x : HexCoord),
      let cells := (rgPlanarPatternSupportFinset (p root).1).image Prod.fst
      QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
        cells.image (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) →
    let RootedLift := {Z : Fin (m + 1) → rgPeriodLattice T.basis //
      x ∈ @Finset.image HexCoord HexCoord (fun a b => Classical.propDecidable (a = b))
        (fun v => v + (Z root).val) cells}
    let CP (Z : RootedLift) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, selectedPatchMatrix (patch (columns j).1) w l (columns j).2 *
        dressedSourceFastSpatialMatrixElement F z
          (torusFirstStepModeCoordinates
            (((patch (rows i).1).white (rows i).2 + (Z.val (rows i).1).val) -
              ((patch (columns j).1).black l + (Z.val (columns j).1).val)))
    let planar (Z : RootedLift) := ΦP *
      torusFirstStepBBFCoordinateSummand (d := d) vacuum (CP Z) Fin.elim0 ∅ S h Fin.elim0
    let torus := ΦT * torusFirstStepBBFCoordinateSummand (d := d) vacuum C Fin.elim0 ∅ S h Fin.elim0
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    let rowMass (i : Fin S.toList.length) :=
      ∑' γ : torusFirstStepModePeriodLattice T,
        let d := firstBalanceBlackCentre (patch (col i).1) (col i).2 -
          torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
        firstIntegrationTreeSpatialWeight C₁.rowExponent d * D.envelope d
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 < η →
      ∃ (k : ℕ) (hk : k + 1 = q - S.toList.length),
        let c j := contractionResidualWhite h (finCongr hk j)
        let R : Fin (k + 1) → ℝ := fun _ => Real.sqrt (1 + c₀ ^ 2)
        let B (j : Fin (k + 1)) :=
          if (patch (columns (c j)).1).IsWhiteInterior (columns (c j)).2 then 1
          else max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
        Summable planar ∧
          ‖torus - ∑' Z, planar Z‖ ≤ ‖ΦT‖ *
            (((C₀ * (2 / η ^ 2)) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
                ∏ i, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p i).1 : ℝ))) *
                (∏ i, rowMass i) * ((∏ i, R i) * ∏ j, B j)) := by
  intro Cg
  have hC₀ := hfast.column_pos
  have hbound := lastMode_movingVacuum_canonicalSignedDefect_le_of_matchedKernel_and_fastBounds F hfast
  intro a ha haa Ξ _ A T hT β hβ ξ hξ Q m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweight hkernel hexponent n patch words role q counts hbal f vacuum rows columns
    w ST K C ΦT ΦP d S hS h hcompat root x cells hx RootedLift CP planar torus row col rowMass
    c₀ η hc₀ hη
  have hn (v) : n v = rgPlanarPatternSize (p v).1 := firstTreeCanonicalInputData_size L M (p v)
  have hnpos (v) : 0 < n v := (hn v).symm ▸ rgPlanarPatternSize_pos (p v).1
  have hq : q = ∑ v, n v := counts.2.2
  have hqmin : m + 1 ≤ q := by
    calc
      m + 1 = ∑ _ : Fin (m + 1), (1 : ℕ) := by simp
      _ ≤ ∑ v, n v := Finset.sum_le_sum fun v _ => hnpos v
      _ = q := hq.symm
  have hlen : S.toList.length + 1 = m + 1 := by
    simpa only [Finset.length_toList, Fintype.card_fin] using wickSpanningTrees_card hS
  let k := q - S.toList.length - 1
  have hk : k + 1 = q - S.toList.length := by dsimp only [k]; omega
  have hcount : (k + 1 : ℝ) ≤ ∑ v, (rgPlanarPatternSize (p v).1 : ℝ) := by
    have hqsize : q = ∑ v, rgPlanarPatternSize (p v).1 := by simpa only [hn] using hq
    have hnat : k + 1 ≤ ∑ v, rgPlanarPatternSize (p v).1 := by
      rw [hk, ← hqsize]
      exact Nat.sub_le _ _
    exact_mod_cast hnat
  have hslot := lastMode_movingVacuum_canonicalBBF_eq_fullHistories (d := d) n
    (torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance ST F z y))
    (firstTreePatchSlotIndex n) (firstTreePatchSlotIndex n) (fun _ => 0)
  have hcmp := hbound a ha haa A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    D a₁ hweight hkernel hexponent rows columns S hS h hk (d := d) vacuum hslot.1 hslot.2.1
    hcompat root ⟨0, hnpos root⟩ x hx c₀ η hc₀ hη hcount
  let entry (Z : RootedLift) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    ∑ l, K (columns j).1 l (columns j).2 * lastMode_movingFastPairImage T F z y
      ((patch (columns j).1).black l + (Z.val (columns j).1).val)
      ((patch (rows i).1).white (rows i).2 + (Z.val (rows i).1).val) 0
  let g (Z : RootedLift) :=
    torusFirstStepBBFCoordinateSummand (d := d) vacuum (entry Z) Fin.elim0 ∅ S h Fin.elim0
  have hg : Summable g := hcmp.1
  have hP : HasSum planar (ΦT * ∑' Z, g Z) := by
    refine (hg.hasSum.mul_left ΦT).congr_fun fun Z => ?_
    symm
    exact lastMode_movingVacuum_principalTerm_eq A T hT Q L M w y hy₀ hy₁ hy₂ F z p hi hsmall
      (fun v => (Z.val v).val) Finset.univ hbal counts.2.1 vacuum S h
  refine ⟨k, hk, hP.summable, ?_⟩
  rw [hP.tsum_eq]
  dsimp only [torus]
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left hcmp.2 (norm_nonneg _)

end TiltedIsing.Impl.Transfer
