-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuarticCollapse
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedQuartic
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchSector
import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticRemainder
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import Mathlib.Tactic

/-! # The prepared four-leg branch on the receiving packet -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem receivingBranchQuartic_lowForm (D : InfraredShellData)
    {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b) (K : JetKernel chartCellFermi)
    (hK : K.FiniteAt κ b (infraredScale D 1)) (q : Probe 1 4) :
    let φ := preparedParentCellProbe D q
    let t := infraredScale D 1
    (printedPreparedReceivingRepresentative D 1 K).lowForm 2 φ =
      K.lowForm 2 φ + (-(2 * (K.localReadout t).quartic)) *
        (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
          localQuartic 1 1 1 (preparedParentChargeProbe q γ)) := by
  intro φ t
  let κ' := κ / Real.sqrt 2
  have hκ' : 0 < κ' := by dsimp [κ']; positivity
  have hrate : Real.sqrt 2 * κ' = κ := by dsimp [κ']; field_simp
  have h := preparedParentInheritedQuartic_lowForm_of_finiteAt_rate κ' hκ' D 1 le_rfl b hb
    K (hrate ▸ hK) le_rfl φ (preparedParentCellProbe_summableFirst D le_rfl q)
  have hcorr := receivingQuadratic_value_eq_zero_of_ne_two D 1 K 4 (by decide)
  have hform : (printedPreparedReceivingRepresentative D 1 K).lowForm 2 φ =
      (((chartTwoStartUnitCandidate D).rem 1 K).add
        (preparedParentInheritedQuarticMark D 1 K)).lowForm 2 φ := by
    simp only [printedPreparedReceivingRepresentative, JetKernel.lowForm, JetKernel.add,
      show 2 + 2 = 4 by decide, hcorr, add_zero]
  rw [hform, h]
  exact congrArg (K.lowForm 2 φ + ·) (preparedParentQuarticKernel_lowForm_complex D _ q)

private theorem receivingBranchQuartic_placement_pairing (D : InfraredShellData)
    (a z : ℝ) (k : ℕ) (children : Fin (k + 2) → BareEndpoint) (q : Probe 1 4) :
    let τ : ShellTree 0 := ⟨k + 1, children⟩
    let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    let F := printedPreparedTopPlacementSymbol a τ 1
    (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
      ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 1 γ)) =
      rescaleEven z 1 * (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
        torusPairing (preparedParentChargeProbe q γ) (F γ)) -
        (rescaleEven z 1 * F id 0) * (printedPreparedFibreFactor 4 *
          ∑ γ : Fin 4 → Fin 4, localQuartic 1 1 1 (preparedParentChargeProbe q γ)) := by
  intro τ past F
  have hp (γ : Fin 4 → Fin 4) :
      (∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 1 γ)) =
      rescaleEven z 1 * (torusPairing (preparedParentChargeProbe q γ) (F γ) -
        F id 0 * localQuartic 1 1 1 (preparedParentChargeProbe q γ)) := by
    let qγ := preparedParentChargeProbe q γ
    have hγ : qγ.color = γ := rfl
    have h := (printedPreparedBareBranch_preparedQuartic_hasSum D a z k children qγ).tsum_eq
    rw [hγ] at h
    exact h
  simp_rw [hp, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum]
  ring

/-- The prepared shell-one four-leg branch fibre has the tested printed
value. The subtraction uses the same branch's signed quartic zero mode
before the single field normalization. -/
theorem printedPreparedShellOneBareBranchFibre_hasSum_quartic (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (k : ℕ) (children : Fin (k + 2) → BareEndpoint) (q : Probe 1 4),
      let S := printedPreparedShellOneSeed D a z
      let τ : ShellTree 0 := ⟨k + 1, children⟩
      let p₀ : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
      HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
        (S.term i.val).lowForm 2 (preparedParentCellProbe D q))
        (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
          ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
            (TreeWords.symbol ((τ.words a 0 p₀ 0 p).flatMap (prepareWord z)) 1 γ)) := by
  classical
  obtain ⟨r₀, hr₀, hRaw⟩ := printedPreparedTopBranchFibre_hasSum_physical D
  obtain ⟨r₁, hr₁, hCollapse⟩ := printedPreparedBare_branchQuartic_collapse D
  obtain ⟨κ, b, hκ, hb, hSeed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨A, r₂, _, hr₂, hSeed⟩ := hSeed κ b hκ le_rfl le_rfl
  refine ⟨min r₀ (min r₁ r₂), lt_min hr₀ (lt_min hr₁ hr₂), ?_⟩
  intro a z ha hz k children q S τ p₀
  let branchSectorFintype := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children 1
  let F := printedPreparedTopPlacementSymbol a τ 1
  let t := infraredScale D 1
  let s := infraredScale D 0
  let φ := preparedParentCellProbe D q
  let O := printedPreparedTopOutput D a
  let R (i : PrintedPreparedBareBranchSector children 1) := O.term (.inr (.inr ⟨k, i.val, children⟩))
  let K (i : PrintedPreparedBareBranchSector children 1) := (R i).normalize (1 + (z : ℂ))
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hK (i : PrintedPreparedBareBranchSector children 1) : (K i).FiniteAt κ b t := by
    have h := (hSeed a z (ha.trans_le (le_trans (min_le_right _ _) (min_le_right _ _))) hz).1
      (.inr (.inr ⟨k, i.val, children⟩))
    have hKn : wickJoinedNormAt (K i) κ b t ≤ (wickJoinedReweight (K i) κ s).pretrimNorm κ b s := by
      rw [show t = s / 2 from infraredScale_succ D 0]
      exact wickJoinedNormAt_half_le_reweight_pretrim (K i) κ b s hκ.le hs
    exact (wickNormAt_le_joinedNormAt (K i) κ b t hκ.le ht.le).trans_lt (hKn.trans_lt h)
  have h := printedPreparedShellOneBareBranchFibre_hasSum_sector D a z k children 1 q
  change HasSum _ (∑ i : PrintedPreparedBareBranchSector children 1,
    (printedPreparedReceivingRepresentative D 1 (K i)).lowForm 2 φ) at h
  let J := printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
    localQuartic 1 1 1 (preparedParentChargeProbe q γ)
  have hsum : (∑ i : PrintedPreparedBareBranchSector children 1,
      (printedPreparedReceivingRepresentative D 1 (K i)).lowForm 2 φ) =
      (∑ i, (K i).lowForm 2 φ) + (∑ i, -(2 * ((K i).localReadout t).quartic)) * J := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => receivingBranchQuartic_lowForm D hκ hb (K i) (hK i) q
  have hW : (∑ i, -(2 * ((K i).localReadout t).quartic)) = -(rescaleEven z 1 * F id 0) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    exact congrArg Neg.neg (hCollapse a (ha.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))) k children z)
  have hKraw : (∑ i, (K i).lowForm 2 φ) = rescaleEven z 1 * (printedPreparedFibreFactor 4 *
      ∑ γ : Fin 4 → Fin 4, torusPairing (preparedParentChargeProbe q γ) (F γ)) := by
    simp_rw [K, normalizedRawQuartic_lowForm, ← Finset.mul_sum]
    apply congrArg (rescaleEven z 1 * ·)
    have h₀ := (printedPreparedTopBranchFibre_hasSum_sector D a k children 1 q).unique
      (hRaw a (ha.trans_le (min_le_left _ _)) k children 1 q)
    refine h₀.trans (congrArg (printedPreparedFibreFactor 4 * ·) (Finset.sum_congr rfl fun γ _ => ?_))
    let qγ := preparedParentChargeProbe q γ
    have hγ : qγ.color = γ := rfl
    have hp := printedPreparedTopPlacementSymbol_pairing a τ 1 qγ
    rw [hγ] at hp
    exact hp
  rw [hsum, hW, hKraw, neg_mul, ← sub_eq_add_neg] at h
  have hpair := receivingBranchQuartic_placement_pairing D a z k children q
  exact hpair.symm ▸ h

end TiltedIsing.Impl.Reference.GMT17Printed
