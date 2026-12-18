-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWeightedPatchHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPatchSupport
public import TiltedIsing.Impl.RG.FirstTreesSupportProducts
import Mathlib.Tactic

/-! # Physical support-tree weights for the absorbed bare vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory Matrix Lozenge Weak51
open scoped ENNReal

/-- The original finite histories, including fat supports, are bounded
by actual physical support trees. The support need only contain the
chosen patch sites, and the two occurrence enumerations may differ. -/
theorem vacuumPlanar_absorbedWeightedHistoryMass_le_supportProducts_of_localMass
    {C₀ : FirstStepFamilyConstants} {q r : ℕ} {n t : Fin (r+1) → ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (cutoff : Fin 2)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C₀.ordinaryMass) u W B)
    (P : ∀ v, SelectedPatchSupport (n v) (t v)) (white black : Fin q ≃ Σ v, Fin (n v))
    (weighted : HexCoord → ℂ) (support : Fin (r+1) → Finset HexVertex)
    (hwhite : ∀ v i, whiteVertex ((P v).white i) ∈ support v)
    (hblack : ∀ v i, blackVertex ((P v).black i) ∈ support v) (M : ℝ) (hM : 0 ≤ M) :
    let g w := physicalTorusUVLocalCorrection (sourceFastSetup F z) O cutoff w
    let μ : Measure (ℝ × ℝ) := volume.prod volume
    let f := physicalVacuumNativeLatticeRow F z O cutoff
    let vb (i : Fin q) := (white i).1
    let vw (j : Fin q) := (black j).1
    let x (i : Fin q) := torusFirstStepModeCoordinates ((P (vb i)).white (white i).2)
    let y (j : Fin q) := torusFirstStepModeCoordinates ((P (vw j)).black (black j).2)
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j => f (x i - y j)
    let Cw : Matrix (Fin q) (Fin q) ℂ := fun i j => weighted (x i - y j)
    let L := Real.sqrt (1 + u ^ 2 + 2 * M)
    let R (j : Fin q) := Real.sqrt ((max 1 ‖B (firstNodePatchForm (P (vw j)) D.weights (black j).2)‖) ^ 2 + 18 * M)
    (∀ w, Integrable (g w) μ) →
    (∀ w, ((2 * Real.pi) ^ 2)⁻¹ * (∫ q, ‖g w q‖ ∂μ) ≤ M) →
    ENNReal.ofReal ((∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∑ h ∈ compatibleContractionHistories S.toList vb vw,
        ‖contractionCovarianceProduct Cw h‖ * ‖outerResidualIntegral S vb vw h C‖) *
      (∏ v, ‖(selectedPatchMatrix (P v) D.weights).det‖)) ≤
      ENNReal.ofReal ((∏ _i : Fin q, L) * ∏ j, R j) *
        ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine weighted)
            (support (firstTreeLabelledParent S j)) (support j.succ) := by
  classical
  intro g μ f vb vw x y C Cw L R hg hmass
  let k (a b : HexVertex) : ℝ≥0∞ :=
    ENNReal.ofReal ‖weighted (torusFirstStepModeCoordinates a.1 - torusFirstStepModeCoordinates b.1)‖ +
      ENNReal.ofReal ‖weighted (torusFirstStepModeCoordinates b.1 - torusFirstStepModeCoordinates a.1)‖
  let w (i : Fin q) := whiteVertex ((P (vb i)).white (white i).2)
  let b (j : Fin q) := blackVertex ((P (vw j)).black (black j).2)
  have hiw : Function.Injective (fun i => (vb i,w i)) := by
    intro i j h
    apply white.injective
    rcases hi : white i with ⟨a,i'⟩
    rcases hj : white j with ⟨d,j'⟩
    have had : a = d := by simpa only [vb, hi, hj] using congrArg Prod.fst h
    subst d
    have hsite : (P (white i).1).white (white i).2 = (P (white j).1).white (white j).2 :=
      congrArg (fun p : Fin (r+1) × HexVertex => p.2.1) h
    rw [hi, hj] at hsite
    exact congrArg (Sigma.mk a) ((P a).white_injective hsite)
  have hib : Function.Injective (fun j => (vw j,b j)) := by
    intro i j h
    apply black.injective
    rcases hi : black i with ⟨a,i'⟩
    rcases hj : black j with ⟨d,j'⟩
    have had : a = d := by simpa only [vw, hi, hj] using congrArg Prod.fst h
    subst d
    have hsite : (P (black i).1).black (black i).2 = (P (black j).1).black (black j).2 :=
      congrArg (fun p : Fin (r+1) × HexVertex => p.2.1) h
    rw [hi, hj] at hsite
    exact congrArg (Sigma.mk a) ((P a).black_injective hsite)
  have htree := firstTreeEndpointSum_le_supportProducts vb vw Cw w b support k (fun _ _ => add_comm _ _)
    hiw hib (fun i => hwhite _ _) (fun i => hblack _ _) (fun _ _ => le_add_of_nonneg_right bot_le)
  have hhist := vacuumPlanar_absorbedWeightedHistoryMass_of_localMass
    F z O cutoff D hD u W B hGram P white black weighted M hM hg hmass
  apply (ENNReal.ofReal_le_ofReal hhist).trans
  rw [ENNReal.ofReal_mul (firstTreeEndpointSum_nonneg vb vw Cw),
    ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
      (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))]
  refine (mul_le_mul_of_nonneg_right htree bot_le).trans_eq ?_
  rw [mul_left_comm]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  have hscale : vacuumPlanarAbsorbedLine weighted = fun a b => ENNReal.ofReal (Real.exp 2) * (2 * k a b) := by
    funext a b
    change (2 * ENNReal.ofReal (Real.exp 2)) * k a b = _
    ac_rfl
  rw [hscale]
  simp_rw [firstTreeSupportEdge_smul (ENNReal.ofReal (Real.exp 2)) (fun a b => 2 * k a b)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_comm (r : ℝ) 2, mul_comm]

end TiltedIsing.Impl.RG.Packet3

