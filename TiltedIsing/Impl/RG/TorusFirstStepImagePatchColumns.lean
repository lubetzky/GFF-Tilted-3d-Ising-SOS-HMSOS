-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyPatch
public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
import TiltedIsing.Impl.RG.FirstTreesPatchEndpoints

/-! # Periodized images of selected patch columns -/

public section

open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge

/-- Periodization commutes with the selected column map. The finite
column combination is kept inside each image, preserving the interior
symbol cancellation used in the fat-patch Gram and row estimates. -/
theorem torusFirstStep_patchColumnImage_hasSum_of_summable
    {n t : ℕ} (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (f : HexCoord → ℂ) (Γ : AddSubgroup HexCoord) (τ : AddChar Γ ℂ)
    (i : Fin n) (x : HexCoord)
    (hf : ∀ z, Summable (fun γ : Γ => τ γ * f (z + γ.val))) :
    HasSum (fun γ : Γ => τ γ * firstStepFamilyBlackKernel S w f i (x + γ.val))
      (firstStepFamilyBlackKernel S w (firstStepTwistedImageSum Γ τ f) i x) := by
  unfold firstStepFamilyBlackKernel firstStepTwistedImageSum
  let z j := selectedPatchFourierCoord (-S.black j) - (firstBalanceBlackCentre S i - x)
  have H := hasSum_sum (s := Finset.univ) (fun j : Fin n => fun _ =>
    (hf (z j)).hasSum.mul_left (selectedPatchMatrix S w j i))
  refine H.congr_fun fun γ => ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hz : selectedPatchFourierCoord (-S.black j) -
      (firstBalanceBlackCentre S i - (x + γ.val)) = z j + γ.val := by
    dsimp only [z]
    abel
  rw [hz, mul_left_comm]

/-- A selected fast column has a weighted absolute image row bounded by
the planar fast majorant. The same bound applies to interior, restricted
and complement columns, with the column combination still intact. -/
theorem torusFirstStep_patchFastColumnImage_budget (D : TorusFirstStepCutoff) :
    ∃ a > 0, ∀ {n t : ℕ} (S : SelectedPatchSupport n t) (Γ : AddSubgroup HexCoord)
      (τ : AddChar Γ ℂ) (hτ : ∀ γ, ‖τ γ‖ = 1) (i : Fin n) (x : HexCoord),
      let f := firstStepFamilyBlackKernel S D.cutoff.weights
        (firstIntegrationFastKernel D.cutoff) i
      let mass (γ : Γ) := firstIntegrationSpatialWeight a (x + γ.val) * ‖τ γ * f (x + γ.val)‖
      Summable mass ∧
        (∑' γ, mass γ) ≤
          ∑' z, firstIntegrationSpatialWeight a z * firstIntegrationFastMajorant D.cutoff z := by
  obtain ⟨a, ha, hf⟩ :=
    firstIntegrationFastKernel_weightedSummable D.cutoff D.insideFourierBoundary
  refine ⟨a, ha, ?_⟩
  intro n t S Γ τ hτ i x f mass
  let major (z : HexCoord) := firstIntegrationSpatialWeight a z * firstIntegrationFastMajorant D.cutoff z
  have hm : Summable major := firstIntegrationFastMajorant_summable_of_fastKernel D.cutoff a ha.le hf
  have hnonneg z : 0 ≤ major z :=
    mul_nonneg (Real.exp_nonneg _) (firstIntegrationFastMajorant_nonneg D.cutoff z)
  let pos (γ : Γ) := x + γ.val
  have hinj : Function.Injective pos := fun _ _ h => Subtype.ext (add_left_cancel h)
  have hpoint γ : mass γ ≤ major (pos γ) := by
    have he (z : HexCoord) : f z = correctGramCovariance D.cutoff
        (firstNodePatchForm S D.cutoff.weights i) (firstBalanceBlackCentre S i - z) := by
      rw [firstNodePatchForm_covariance]
      rfl
    have hcentre : (firstTreePatchBlackPosition S i).1 = firstBalanceBlackCentre S i := by
      unfold firstTreePatchBlackPosition firstBalanceBlackCentre
      split <;> rfl
    simp only [mass, major, pos, norm_mul, hτ, one_mul]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    rw [he]
    have h := firstTreePatchCovariance_majorant S D.cutoff i (firstBalanceBlackCentre S i - (x + γ.val))
    rwa [hcentre, sub_sub_cancel] at h
  have H := hm.comp_injective hinj
  have hs := H.of_nonneg_of_le (fun γ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hpoint
  refine ⟨hs, (hs.tsum_le_tsum hpoint H).trans ?_⟩
  exact tsum_comp_le_tsum_of_inj hm hnonneg hinj

/-- The weighted image mass for a transformed external black field
uses the black field's actual padded node cost. In particular an
interior image stays a sample of the combined column kernel. -/
theorem torusFirstStep_patchExternalColumnImage_budget_of_summable
    {n t : ℕ} (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hf : Summable (fun z => firstIntegrationSpatialWeight a z *
      ‖firstIntegrationExternalKernel w ζ (2 * d) 0 z‖))
    (Γ : AddSubgroup HexCoord) (τ : AddChar Γ ℂ) (hτ : ∀ γ, ‖τ γ‖ = 1)
    (i : Fin n) (x : HexCoord) :
    let f := firstBalanceBlackKernel S w ζ (2 * d) i
    let mass (γ : Γ) := firstIntegrationSpatialWeight a (x + γ.val) *
      ‖(c / Real.sqrt d : ℝ) • (τ γ * f (x + γ.val))‖
    Summable mass ∧ (∑' γ, mass γ) ≤ firstNodeBlackExternalCost S w ζ d a c i := by
  intro f mass
  let pos (γ : Γ) := x + γ.val
  let normRow z := firstIntegrationSpatialWeight a z * ‖f z‖
  let offset (j : Fin n) := selectedPatchFourierCoord (-S.black j) - firstBalanceBlackCentre S i
  let entry (j : Fin n) z := selectedPatchMatrix S w j i *
    firstIntegrationExternalKernel w ζ (2 * d) 0 (z + offset j)
  let row (j : Fin n) z := firstIntegrationSpatialWeight a z * ‖entry j z‖
  have hentry (z : HexCoord) : f z = ∑ j, entry j z := by
    unfold f firstBalanceBlackKernel
    apply Finset.sum_congr rfl
    intro j _
    unfold entry offset
    congr 2
    abel
  have hr (j : Fin n) : Summable (row j) := by
    have H := (firstIntegration_weightedSummable_shift ha hf (offset j)).mul_left
      ‖selectedPatchMatrix S w j i‖
    simpa [row, entry, norm_mul, mul_left_comm] using H
  have hs : Summable normRow := by
    refine (summable_sum (s := Finset.univ) (fun j _ => hr j)).of_nonneg_of_le
      (fun z => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) ?_
    intro z
    rw [show normRow z = firstIntegrationSpatialWeight a z * ‖∑ j, entry j z‖ by
      rw [← hentry]]
    simp only [row, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)
  have hnonneg : ∀ z, 0 ≤ normRow z :=
    fun z => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hinj : Function.Injective pos := fun _ _ h => Subtype.ext (add_left_cancel h)
  have hg : 0 ≤ c / Real.sqrt d := div_nonneg hc (Real.sqrt_nonneg _)
  have he : mass = fun γ => (c / Real.sqrt d) * normRow (pos γ) := by
    funext γ
    simp only [mass, normRow, pos, norm_smul, Real.norm_eq_abs, abs_of_nonneg hg,
      norm_mul, hτ, one_mul, mul_left_comm]
  rw [he]
  refine ⟨(hs.comp_injective hinj).mul_left _, ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hs hnonneg hinj) hg).trans_eq
  unfold firstNodeBlackExternalCost firstIntegrationExternalWeightedL1
  change _ = c * (∑' z, normRow z) / Real.sqrt d
  ring

end TiltedIsing.Impl.RG
