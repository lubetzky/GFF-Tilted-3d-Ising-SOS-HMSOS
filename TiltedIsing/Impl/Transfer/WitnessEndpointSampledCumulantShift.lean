-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledMatchedForestBothShifts
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledForestMarkedCost
import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
import Mathlib.Tactic

/-! # The signed sampled cumulant difference summed over rooted anchors -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Expand the two cumulants with the same compatible
BBF histories before taking absolute values. The fixed signed
coefficient of each history has absolute value one. -/
theorem witnessEndpoint_vertexCumulant_sub_le_histories
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C C' : Matrix (Fin q) (Fin q) ℂ) :
    let Hist := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let value (A : Matrix (Fin q) (Fin q) ℂ) (h : Hist) :=
      (∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex A t h.2.val).det) *
        contractionCovarianceProduct A h.2.val
    ‖renormalizedVertexCumulant a C' - renormalizedVertexCumulant a C‖ ≤
      ∑ h, ‖value C' h - value C h‖ := by
  classical
  intro Hist value
  have heq (A : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexCumulant a A = ∑ h : Hist, renormalizedVertexBBFChannel a A h.1.val h.2.val := by
    rw [renormalizedVertexCumulant_eq_bbf a heven A, Fintype.sum_sigma]
    apply (Finset.sum_coe_sort _ _).symm.trans
    apply Finset.sum_congr rfl
    intro T _
    exact (Finset.sum_coe_sort _ _).symm
  let m := (monomialBasis n).coord (renormalizedExternalMonomial n)
    (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
  have hm : ‖m‖ = 1 := renormalizedExternalExtractionCost_eq_one n
  have hchan (A : Matrix (Fin q) (Fin q) ℂ) (h : Hist) :
      renormalizedVertexBBFChannel a A h.1.val h.2.val =
        (a.wickSign * (contractionHistorySign h.2.val : ℂ) * m) * value A h := by
    dsimp only [renormalizedVertexBBFChannel, m, value]
    ring
  obtain ⟨sign, hsign⟩ := a.wickSign_is_unit_sign
  rw [heq C', heq C, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro h _
  rw [hchan, hchan, ← mul_sub, norm_mul, norm_mul, norm_mul, hm, hsign]
  simp only [firstTree_unitSign_norm, one_mul, le_refl]

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. At a fixed colour and external-leg selection,
sum the signed difference on the sampled shell over the actual pinned
vertex anchors. All compatible histories have the same uniform bound.
Their existing assignment count is the multiplicity used by the
degree summation. The shifts may be nonzero only at the chosen
marked slots, and their cost is proportional to the marked degree. -/
theorem witnessEndpoint_sampledCumulantAnchorSum_le_of_shellBudget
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
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)),
          (∀ i, Even (a.words i).length) →
          ∀ (root : Fin (r + 1)) (left right : Fin q → JetLeg)
            (u v : Fin q → ℤ × ℤ) (l w : Fin q → Q[Γ]) (d : ℝ), 0 ≤ d →
          (∀ i, a.blackVertex i ≠ root → u i = 0) →
          (∀ i, a.whiteVertex i ≠ root → v i = 0) →
          (∀ i, momentumNorm (rgIntegerDisplacement (u i)) ≤ d) →
          (∀ i, momentumNorm (rgIntegerDisplacement (v i)) ≤ d) →
          let X := {x : Fin (r + 1) → Q[Γ] // x root = 0}
          let Lpos (x : X) i := l i + x.val (a.blackVertex i)
          let Rpos (x : X) k := w k + x.val (a.whiteVertex k)
          let M (x : X) : Matrix (Fin q) (Fin q) ℂ :=
            fun i k => P (left i, Lpos x i) (right k, Rpos x k)
          let M' (x : X) : Matrix (Fin q) (Fin q) ℂ :=
            fun i k => (τ (infraredLabelFlavor (left i).1) (u i))⁻¹ *
              τ (infraredLabelFlavor (right k).1) (v k) *
              P (left i, Lpos x i + (u i : Q[Γ])) (right k, Rpos x k + (v k : Q[Γ]))
          let L := (C.c₁ / C.cΓ) / s ^ 2
          let capacity i := Nat.card {p : Fin q ⊕ Fin q //
            Sum.elim a.blackVertex a.whiteVertex p = i}
          (∑ x : X, ‖renormalizedVertexCumulant a (M' x) - renormalizedVertexCumulant a (M x)‖) ≤
            (Nat.card (JetKernelOneStepAssignedWickTrees capacity) : ℝ) *
              (K * (capacity root : ℝ) * (s * d * Real.exp ((C.κ / 16) * Real.sqrt (s * d))) * L ^ r) := by
  classical
  obtain ⟨ε, K, hε, hK, hForest⟩ :=
    witnessEndpoint_sampledMatchedForestAnchorSum_le_of_shellBudget D C H lo Imax cPlanar
      hH hlo hI hInv hcost
  refine ⟨ε, 2 * K, hε, by positivity, ?_⟩
  intro κ₀ ρ₀ O hO hBudget T hT θ hθ J hstop j hj RN hz Γ s τ P r q n a heven root left right
    u v l w d hd hu hv hU hV X Lpos Rpos M M' L capacity
  let Hist := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let value (A : Matrix (Fin q) (Fin q) ℂ) (h : Hist) :=
    (∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex A t h.2.val).det) *
      contractionCovarianceProduct A h.2.val
  let defect (h : Hist) (x : X) := ‖value (M' x) h - value (M x) h‖
  let b := Finset.univ.filter (fun i : Fin q => a.blackVertex i = root)
  let w' := Finset.univ.filter (fun i : Fin q => a.whiteVertex i = root)
  have hb (i : Fin q) (hi : i ∉ b) : u i = 0 := hu i (by simpa [b] using hi)
  have hw (i : Fin q) (hi : i ∉ w') : v i = 0 := hv i (by simpa [w'] using hi)
  have hcap : capacity root = b.card + w'.card := by
    dsimp only [capacity]
    rw [Nat.card_congr (Equiv.subtypeSum
      (p := fun p : Fin q ⊕ Fin q => Sum.elim a.blackVertex a.whiteVertex p = root))]
    simp [b, w', Nat.card_eq_fintype_card, Fintype.card_subtype]
  let loss := s * d * Real.exp ((C.κ / 16) * Real.sqrt (s * d))
  let bound := 2 * K * (capacity root : ℝ) * loss * L ^ r
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hbound : 0 ≤ bound := by
    dsimp only [bound, loss, L]
    positivity [C.c₁_pos, C.cΓ_pos]
  have hhist (h : Hist) : (∑ x : X, defect h x) ≤ bound := by
    have hh := hForest O hO hBudget T hT θ hθ J hstop j hj hz h.1.val h.1.property
      root a.blackVertex a.whiteVertex h.2 left right u v l w
    have hlen := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
    refine hh.trans ?_
    change K * _ * L ^ h.1.val.toList.length ≤ bound
    rw [congrArg (L ^ ·) hlen]
    have hcost := witnessEndpoint_sampledForestMarkedCost_le h.2.val u v b w' s C.κ d
      hs.le C.κ_pos.le hd hb hw hU hV
    rw [← hcap] at hcost
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hK.le)
      (pow_nonneg (by dsimp only [L]; positivity [C.c₁_pos, C.cΓ_pos]) _)).trans_eq ?_
    dsimp only [bound, loss]
    ring
  calc
    _ ≤ ∑ x : X, ∑ h : Hist, defect h x :=
      Finset.sum_le_sum fun x _ => witnessEndpoint_vertexCumulant_sub_le_histories a heven (M x) (M' x)
    _ ≤ _ := by
      simpa only [tsum_fintype] using
        (jetKernelOneStep_history_spatial_sum_le_count a.blackVertex a.whiteVertex defect bound hbound
          (fun _ => Summable.of_finite) (fun h => by simpa only [tsum_fintype] using hhist h)).2

end TiltedIsing.Impl.Transfer
