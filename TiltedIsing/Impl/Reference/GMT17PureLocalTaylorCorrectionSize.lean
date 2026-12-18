-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarPrefix
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPrefixBudget
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerResidual
import Mathlib.Tactic

/-! # Quantitative size of the actual finite local correction

The comparison with the infinite-volume local values only needs to
control the quadratic value in engineering units. The sampled
irrelevant remainder already has that control on all volumes in the
dyadic window.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster TwoBlock

/-- A bound on the finite-volume local-value defect in the natural
scale units transfers to the normalized local correction actually
inserted in both restarts. The sampling error is uniform in the scale. -/
theorem taylorActualLocalCorrection_activity_le_of_localValueDefect
    (P : GMT20Parameters) (c0 t : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (k : ℕ) (hsize : 2*Real.pi*(2 : ℝ)^k ≤ L)
    {κ ρ δ η : ℝ} (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hz : ‖P.pureLocalScalarRatio c0 t k‖ ≤ 1/2) :
    let I := P.taylorActualRawPrefix c0 t L N k
    let V := P.pureLocalPotential c0 t k
    let F := localValuesDifference (finiteLocalValues c0 L (V L)) (limitLocalValues c0 V)
    (∀ w, (2 : ℝ)^k * ‖F.nu w‖ ≤ η) →
    (∀ w, ‖F.grad w‖ ≤ η) → ‖F.quartic‖ ≤ η →
    (∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 →
      shortMemoryLocalizationGain S.card ≤
        ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) →
    (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ I g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
    let B := 24 * Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) * δ * (2*Real.pi*2^k/L)
    ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ
      (siteRescaleEven (1+P.pureLocalScalarRatio c0 t k)⁻¹
        (taylorJetLocalPolynomial L N (P.taylorActualLocalCorrection c0 t L N k))) g ≤
      ENNReal.ofReal (4*((3*ρ^2+ρ^4)*(η+B))*(L/N)^2) := by
  intro I V F hν hgrad hquartic hgain hI B g
  let C := finiteLocalValues c0 L (taylorJetReadout c0 L N I)
  let r := P.taylorActualLocalCorrection c0 t L N k
  obtain ⟨hCν,hCgrad,hCquartic⟩ := finiteLocalValues_taylorIrrelevant_scaled_le_of_activity
    c0 hL hN k hsize hκ hρ hδ I hI hgain
  have hr : r = localValuesDifference F C := by
    unfold r taylorActualLocalCorrection F C
    simp only [localValuesDifference, V, I]
    congr 1 <;> exact sub_right_comm _ _ _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb : 0 ≤ η+B := add_nonneg hη hB
  have hdν w : ‖r.nu w‖ ≤ (η+B)/(2 : ℝ)^k := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    have H := mul_le_mul_of_nonneg_left (norm_sub_le (F.nu w) (C.nu w))
      (by positivity : 0 ≤ (2 : ℝ)^k)
    rw [mul_add] at H
    rw [hr]
    exact H.trans (add_le_add (hν w) (hCν w))
  have hdg (w : ℤˣ) : ‖r.grad w‖ ≤ η+B := by
    rw [hr]
    exact (norm_sub_le (F.grad w) (C.grad w)).trans (add_le_add (hgrad w) (hCgrad w))
  have hdq : ‖r.quartic‖ ≤ η+B := by
    rw [hr]
    exact (norm_sub_le F.quartic C.quartic).trans (add_le_add hquartic hCquartic)
  have h₁ w : ‖(r.grad w).1‖ ≤ η+B := (le_max_left _ _).trans (hdg w)
  have h₂ w : ‖(r.grad w).2‖ ≤ η+B := (le_max_right _ _).trans (hdg w)
  refine (localCorrection_rescale_le_four κ ρ _ (norm_one_add_inv_le_two hz) r g).trans ?_
  refine (mul_le_mul' le_rfl (taylorJetDiameterPhysicalActivity_localPolynomial_le L N k
    hκ (zero_le_one.trans hρ) r (by positivity) hb hb hdν h₁ h₂ hdq g)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  rw [mul_comm ((2 : ℝ)^k), div_mul_cancel₀ _ (by positivity : (2 : ℝ)^k ≠ 0)]
  ring

end TiltedIsing.Impl.Reference.GMT20Parameters
