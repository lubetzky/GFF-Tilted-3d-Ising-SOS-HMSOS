-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFiniteHistory
public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
public import TiltedIsing.Impl.RG.TruncatedExpectationTreeExpansion
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledForestBothShifts
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledLineLabels
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSpectralSlots
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSelectedCoordinates
import Mathlib.Tactic

/-! # Joint displacement bound at the physical sampled shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The selected lines and residual block are
evaluated on the sampled matched covariance. The local readout
can move arbitrary black and white occurrences with their character
phases. The constant precedes the member, torus, character, tree
and all shifts. Each ordinary line keeps its shell mass. -/
theorem witnessEndpoint_sampledMatchedForestBothShifts_le_of_shellBudget
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants)
    (H lo Imax cPlanar : ℝ) (hH : 0 < H) (hlo : 0 < lo)
    (hI : 1 ≤ Imax) (hInv : ‖jetAdaptedMomentumInverse D‖ ≤ Imax)
    (hcost : C.cΓ = lastMode_physicalShellGramCost H Imax lo C.c₁ cPlanar) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ {κ₀ ρ₀ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀),
        O.FlowIsCausal →
        LastModeSampledF54ShellBudget D O.normalizedShells
          (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
          H lo C →
        ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
        ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
        ∀ J : ℕ, lo ≤ (T.scale : ℝ) * infraredScale D.shell J →
        ∀ j ≤ J,
        let RN := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
        (∀ k ≤ j, |RN.z k| ≤ ε) →
        let Γ := torusFirstStepModePeriodLattice T
        let s := infraredScale D.shell j
        let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
        let P := finiteVolumeJetBBFUnitPairing Γ τ (O.normalizedShells j) s (C.cΓ * s)
        ∀ {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
          (edges : Finset (ForestPair V)) (black white : Fin q → V),
          edges ∈ wickSpanningTrees (V := V) →
          ∀ (h : ContractionHistory q edges.toList.length)
            (left right : Fin q → JetLeg) (u v : Fin q → ℤ × ℤ),
          let I := Fin edges.toList.length
          let bi := jetKernelOneStepHistoryBlackEmbedding h
          let wi := jetKernelOneStepHistoryWhiteEmbedding h
          ∀ (l r : (I → Q[Γ]) → Fin q → Q[Γ]),
            (∀ x i, l x (bi i) - r x (wi i) = x i) →
            let M (x : I → Q[Γ]) : Matrix (Fin q) (Fin q) ℂ :=
              fun i k => P (left i, l x i) (right k, r x k)
            let M' (x : I → Q[Γ]) : Matrix (Fin q) (Fin q) ℂ :=
              fun i k => (τ (infraredLabelFlavor (left i).1) (u i))⁻¹ *
                τ (infraredLabelFlavor (right k).1) (v k) *
                P (left i, l x i + (u i : Q[Γ])) (right k, r x k + (v k : Q[Γ]))
            let R (A : Matrix (Fin q) (Fin q) ℂ) :=
              ∫ t in Set.Icc (fun _ : edges => (0 : ℝ)) (fun _ => 1),
                (wickResidualMatrix edges black white A t h).det
            let value A := R A * contractionCovarianceProduct A h
            let d z := s * momentumNorm (rgIntegerDisplacement z)
            let loss z := d z * Real.exp ((C.κ / 32) * Real.sqrt (d z))
            let L := (C.c₁ / C.cΓ) / s ^ 2
            (∑ x : I → Q[Γ], ‖value (M' x) - value (M x)‖) ≤
              K * ((∑ i : Fin (q - edges.toList.length), d (u (contractionResidualBlack h i))) +
                (∑ i : Fin (q - edges.toList.length), d (v (contractionResidualWhite h i))) +
                ∑ i : I, loss (u (bi i) - v (wi i))) * L ^ edges.toList.length := by
  obtain ⟨ε, K, c, hε, hK, hc, _, hshift⟩ :=
    witnessEndpoint_sampledMatchedLine_le_of_smallHistory D (C.κ / 32) (by positivity [C.κ_pos])
  let A := max (2 * Imax) (K / C.c₁)
  have hA : 0 < A := (show 0 < 2 * Imax by linarith).trans_le (le_max_left _ _)
  refine ⟨ε, A, hε, hA, ?_⟩
  intro κ₀ ρ₀ O hO hBudget T hT θ hθ J hstop j hj RN hz Γ s τ P V _ _ q edges black white
    hedges h left right u v I bi wi l r hcoord M M' R value d loss L
  obtain ⟨hMargin, hShell, _, hline, _⟩ := hBudget.2.2 T hT θ hθ J hstop j hj
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hRad : jetWickAdaptedRadius D j < Real.pi := by
    unfold jetWickAdaptedRadius
    exact (mul_le_mul_of_nonneg_left (by linarith [hs.le]) (norm_nonneg _)).trans_lt hMargin
  have hscale : infraredScale D.shell J ≤ s := by
    change D.shell.dStar.val / (2 : ℝ) ^ J ≤ D.shell.dStar.val / (2 : ℝ) ^ j
    exact div_le_div_of_nonneg_left D.shell.dStar.property.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj)
  have hst : lo ≤ (T.scale : ℝ) * s :=
    hstop.trans (mul_le_mul_of_nonneg_left hscale (by positivity))
  have hτ (w : Fin 2) (x : ℤ × ℤ) : ‖τ w x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (D.shell.p w) x * θ x‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hG : (4 / ((4 * H)⁻¹) ^ 2) * (2 * (4 * H) / Real.pi + lo⁻¹) ^ 2 *
      Imax ^ 2 * C.c₁ * (2 * Imax) ^ 4 ≤ C.cΓ := by
    rw [hcost]
    exact le_max_right _ _
  obtain ⟨U, W, hPair, hU, hW, hLeft, hRight⟩ :=
    witnessEndpoint_sampledGramVectors_both_of_shellBounds Γ (lastMode_shellPeriodBasis T)
      (4 * H) (4 * H)⁻¹ (T.scale : ℝ) lo Imax (by positivity) (by positivity) (by positivity)
      hlo hI (lastMode_shellPeriodBasis_upper T hH.le hT)
      (lastMode_shellPeriodBasis_lower T hH hT) τ hτ D j (C.κ / 2) C.c₁ C.cΓ C.cΓ
      (O.normalizedShells j) hInv hRad hShell hst C.cΓ_pos hG
  let F (z : ℤ × ℤ) := (K / C.cΓ) * d z / s ^ 2 *
    Real.exp ((C.κ / 32) * Real.sqrt (d z))
  have hOrd (l r : JetLeg) : (∑ x : Q[Γ], ‖P (l, x) (r, 0)‖) ≤ L := by
    refine le_trans ?_ (by simpa only [tsum_fintype] using hline l r)
    apply Finset.sum_le_sum
    intro x _
    apply le_mul_of_one_le_right (norm_nonneg _)
    exact Real.one_le_exp (mul_nonneg (half_pos C.κ_pos).le (Real.sqrt_nonneg _))
  have hDiff (l r : JetLeg) (z : ℤ × ℤ) : (∑ x : Q[Γ],
      ‖(τ (infraredLabelFlavor l.1) z)⁻¹ * P (l, x + (z : Q[Γ])) (r, 0) -
        P (l, x) (r, 0)‖) ≤ F z := by
    refine le_trans ?_ (hshift O hO j hz hRad Γ τ hτ C.cΓ C.cΓ_pos l r z)
    apply Finset.sum_le_sum
    intro x _
    apply le_mul_of_one_le_right (norm_nonneg _)
    exact Real.one_le_exp (mul_nonneg (half_pos hc).le (Real.sqrt_nonneg _))
  have hForest := witnessEndpoint_sampledForestBothShifts_le_of_lineBounds Γ τ hτ (O.normalizedShells j)
    s (C.cΓ * s) U W hU hW L (2 * Imax * s) (by positivity) F edges black white hedges h
    left right u v hPair hLeft hRight hOrd hDiff l r hcoord
  refine hForest.trans ?_
  let m := edges.toList.length
  let e := (∑ i : Fin (q - m), d (u (contractionResidualBlack h i))) +
    ∑ i : Fin (q - m), d (v (contractionResidualWhite h i))
  have he : 0 ≤ e := add_nonneg
    (Finset.sum_nonneg fun _ _ => mul_nonneg hs.le (momentumNorm_nonneg _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg hs.le (momentumNorm_nonneg _))
  have hL : 0 ≤ L := by dsimp [L]; positivity [C.c₁_pos, C.cΓ_pos]
  have hE : (2 * Imax * s) *
        ((∑ i : Fin (q - m), momentumNorm (rgIntegerDisplacement (u (contractionResidualBlack h i)))) +
          ∑ i : Fin (q - m), momentumNorm (rgIntegerDisplacement (v (contractionResidualWhite h i)))) =
      (2 * Imax) * e := by simp only [e, d, ← Finset.mul_sum]; ring
  have hF (i : I) :
      F (u (bi i) - v (wi i)) * L ^ (m - 1) =
        (K / C.c₁ * loss (u (bi i) - v (wi i))) * L ^ m := by
    have hm : 0 < m := i.isLt.pos
    have hFactor (z : ℤ × ℤ) : F z = (K / C.c₁ * loss z) * L := by
      dsimp only [F, loss, L]
      field_simp [C.c₁_pos.ne', C.cΓ_pos.ne', hs.ne']
    rw [hFactor, mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
  change ((2 * Imax * s) * _) * L ^ m +
    (∑ i : I, F (u (bi i) - v (wi i))) * L ^ (m - 1) ≤
      A * (e + ∑ i : I, loss (u (bi i) - v (wi i))) * L ^ m
  rw [hE, Finset.sum_mul, show (∑ i : I, F (u (bi i) - v (wi i)) * L ^ (m - 1)) =
      ∑ i : I, (K / C.c₁ * loss (u (bi i) - v (wi i))) * L ^ m from
        Finset.sum_congr rfl fun i _ => hF i,
    ← Finset.sum_mul, ← Finset.mul_sum, ← add_mul, mul_add A]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL _)
  apply add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
  apply mul_le_mul_of_nonneg_right (le_max_right _ _)
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (mul_nonneg hs.le (momentumNorm_nonneg _)) (Real.exp_pos _).le

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Apply the two-colour sampled displacement bound
in the actual rooted coordinates used for the marked tree sum. Each
choice of relative rows is fixed during the sum over pinned vertex
anchors, including the lift and twist phase of each shifted slot. -/
theorem witnessEndpoint_sampledMatchedForestAnchorSum_le_of_shellBudget
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants)
    (H lo Imax cPlanar : ℝ) (hH : 0 < H) (hlo : 0 < lo)
    (hI : 1 ≤ Imax) (hInv : ‖jetAdaptedMomentumInverse D‖ ≤ Imax)
    (hcost : C.cΓ = lastMode_physicalShellGramCost H Imax lo C.c₁ cPlanar) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ {κ₀ ρ₀ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀),
        O.FlowIsCausal →
        LastModeSampledF54ShellBudget D O.normalizedShells
          (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
          H lo C →
        ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
        ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
        ∀ J : ℕ, lo ≤ (T.scale : ℝ) * infraredScale D.shell J →
        ∀ j ≤ J,
        let RN := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
        (∀ k ≤ j, |RN.z k| ≤ ε) →
        let Γ := torusFirstStepModePeriodLattice T
        let s := infraredScale D.shell j
        let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
        let P := finiteVolumeJetBBFUnitPairing Γ τ (O.normalizedShells j) s (C.cΓ * s)
        ∀ {r q : ℕ} (edges : Finset (ForestPair (Fin (r + 1))))
          (_hedges : edges ∈ wickSpanningTrees) (root : Fin (r + 1))
          (black white : Fin q → Fin (r + 1))
          (h : JetKernelOneStepCompatibleHistories edges.toList black white)
          (left right : Fin q → JetLeg) (u v : Fin q → ℤ × ℤ)
          (l w : Fin q → Q[Γ]),
          let I := Fin edges.toList.length
          let bi := jetKernelOneStepHistoryBlackEmbedding h.val
          let wi := jetKernelOneStepHistoryWhiteEmbedding h.val
          let X := {x : Fin (r + 1) → Q[Γ] // x root = 0}
          let Lpos (x : X) i := l i + x.val (black i)
          let Rpos (x : X) k := w k + x.val (white k)
          let M (x : X) : Matrix (Fin q) (Fin q) ℂ :=
            fun i k => P (left i, Lpos x i) (right k, Rpos x k)
          let M' (x : X) : Matrix (Fin q) (Fin q) ℂ :=
            fun i k => (τ (infraredLabelFlavor (left i).1) (u i))⁻¹ *
              τ (infraredLabelFlavor (right k).1) (v k) *
              P (left i, Lpos x i + (u i : Q[Γ])) (right k, Rpos x k + (v k : Q[Γ]))
          let R (A : Matrix (Fin q) (Fin q) ℂ) :=
            ∫ t in Set.Icc (fun _ : edges => (0 : ℝ)) (fun _ => 1),
              (wickResidualMatrix edges black white A t h.val).det
          let value A := R A * contractionCovarianceProduct A h.val
          let d z := s * momentumNorm (rgIntegerDisplacement z)
          let loss z := d z * Real.exp ((C.κ / 32) * Real.sqrt (d z))
          let L := (C.c₁ / C.cΓ) / s ^ 2
          (∑ x : X, ‖value (M' x) - value (M x)‖) ≤
            K * ((∑ i : Fin (q - edges.toList.length), d (u (contractionResidualBlack h.val i))) +
              (∑ i : Fin (q - edges.toList.length), d (v (contractionResidualWhite h.val i))) +
              ∑ i : I, loss (u (bi i) - v (wi i))) * L ^ edges.toList.length := by
  obtain ⟨ε, K, hε, hK, hForest⟩ :=
    witnessEndpoint_sampledMatchedForestBothShifts_le_of_shellBudget D C H lo Imax cPlanar
      hH hlo hI hInv hcost
  refine ⟨ε, K, hε, hK, ?_⟩
  intro κ₀ ρ₀ O hO hBudget T hT θ hθ J hstop j hj RN hz Γ s τ P r q edges hedges root black white
    h left right u v l w I bi wi X Lpos Rpos M M' R value d loss L
  obtain ⟨e, he⟩ := witnessEndpoint_selectedDisplacementEquiv edges hedges root black white h l w
  have heq (x : I → Q[Γ]) (i : I) :
      Lpos (e.symm x) (bi i) - Rpos (e.symm x) (wi i) = x i :=
    (he (e.symm x) i).symm.trans (congrFun (e.apply_symm_apply x) i)
  rw [← e.symm.sum_comp (fun x : X => ‖value (M' x) - value (M x)‖)]
  exact hForest O hO hBudget T hT θ hθ J hstop j hj hz edges black white hedges h.val
    left right u v (Lpos ∘ e.symm) (Rpos ∘ e.symm) heq

end TiltedIsing.Impl.Transfer
