-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartBulkSeriesResponse
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPhysicalPoint
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartBulkSeriesResponse
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPhysicalPoint
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGramReserve
import Mathlib.Tactic
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReceivingComparison
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarForcingRate

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Transfer
open scoped InnerProductSpace

/-- Compare centered series with both the bulk and the sourced input
changed. Both replacements use the same physical covariance through the stop. -/
theorem sourcedBBFGridOrderChart_physical_sub_tsum_norm_le_of_joint_point_of_physicalGram
    (T : RGTorusShape) (D : AdaptedInfraredCutoffData) (k cap : ℕ)
    {κ ρ c₁ cg H I lo cΓ a K Cp : ℝ} (hc₁ : 0 < c₁) (hcg : 0 < cg)
    (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo) (hcΓ : 0 < cΓ)
    (hShape : rgTorusShapeNorm T ≤ H) (hInv : ‖jetAdaptedMomentumInverse D‖ ≤ I)
    (hStop : lo ≤ (T.scale : ℝ) * infraredScale D.shell k)
    (hCost : cg = lastMode_physicalShellGramCost H I lo c₁ cΓ)
    (ha : 0 < a) (hCp : 0 ≤ Cp) (hK : κ + a * Real.sqrt (Real.sqrt 2) ≤ K)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hShell : SourceRGShellBounds D k K c₁ cΓ g)
    (hPoint : ∀ (l m : JetLeg) (x : ℤ × ℤ),
      ‖(sourceRGShellPairing D g).value (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight K (infraredScale D.shell k) x ≤
          Cp * (infraredScale D.shell k) ^ (1 + (l.2.order + m.2.order)))
    (ζ : ℂ) (hζ : ζ ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cg / ρ) ≤ 1) :
    let Γ := torusFirstStepModePeriodLattice T
    let s := infraredScale D.shell k
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    let P := (Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha)
    ∀ {m : ℕ} (e : Fin m → (ℤ × ℤ) ⧸ Γ) (b b' : FiniteVolumeJetChart Γ)
      (u v : SourcedJetChart Γ),
    (c₁ / cg) * max ‖b‖ ‖b'‖ + s ^ 2 * P * max ‖u‖ ‖v‖ ≤ 1 →
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let order (B : FiniteVolumeJetChart Γ) (w : SourcedJetChart Γ) (r : ℕ) :=
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ J
          (fun i => if a i then .sourced m e w else .bulk B)
    Summable (fun r => ‖order b u r - order b' v r‖) ∧
      ‖∑' r, (order b u r - order b' v r)‖ ≤
        6 * ‖u - v‖ + 2 * ((c₁ / cg) * ‖b - b'‖ * ‖v‖) := by
  intro Γ s J P m e b b' u v hsmall hs order
  have hSpare : 0 ≤ K - κ :=
    sub_nonneg.mpr (le_trans (le_add_of_nonneg_right (by positivity)) hK)
  have hShell' : SourceRGShellBounds D k (κ + (K - κ)) c₁ cΓ g := by
    rwa [show κ + (K - κ) = K by ring]
  obtain ⟨_, _, _, _, _, rfl, rfl, hBudget⟩ :=
    lastMode_physicalShellBudget_of_reservedBounds H I lo c₁ cΓ
      (zero_lt_one.trans_le hH) hI hlo hc₁ hcΓ
  obtain ⟨hLine, hGram⟩ := (hBudget T hShape D hInv k κ (K - κ) hSpare g
    (jetWickAdaptedRadius_lt_pi D k) hShell' τ hτ hStop).2
  rw [← hCost] at hLine hGram
  obtain ⟨L, R, hGram, hL, hR⟩ := hGram
  have hPointBudget := Classical.choose_spec (sourcedChart_quotientPoint_uniform hH hlo ha)
  have hPoint' : ∀ l m, ‖J l m‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - m.2) ≤ P :=
    hPointBudget.2 T hShape D k hCp g hShell hPoint hStop τ hτ cg κ hcg hκ hK
  have hTranslate (t : (ℤ × ℤ) ⧸ Γ) (l r : JetLeg × ((ℤ × ℤ) ⧸ Γ)) :
      J (l.1, l.2 + t) (r.1, r.2 + t) = J l r := by
    simp only [J, finiteVolumeJetBBFUnitPairing, add_sub_add_right_eq_sub]
  have hΛ : 0 ≤ c₁ / cg := div_nonneg hc₁.le hcg.le
  have hP : 0 ≤ P := mul_nonneg (div_nonneg hCp hcg.le) hPointBudget.1.le
  have hSourceSmall : (c₁ / cg) * ‖b‖ + s ^ 2 * P * max ‖u‖ ‖v‖ ≤ 1 :=
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left ‖b‖ ‖b'‖) hΛ) le_rfl).trans hsmall
  have hBulkSmall : (c₁ / cg) * max ‖b‖ ‖b'‖ + s ^ 2 * P * ‖v‖ ≤ 1 :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right ‖u‖ ‖v‖) (by positivity))).trans hsmall
  obtain ⟨hu, hSource⟩ := sourcedBBFGridOrderChart_centered_sub_tsum_norm_le_of_point
    Γ (cap := cap) τ hτ e κ ρ s cg (c₁ / cg) P hκ hρ hs hcg hΛ hP ζ hζ J
    hTranslate L R hGram hL hR hLine hPoint' b u v hSourceSmall hreserve
  obtain ⟨hv, hBulk⟩ := sourcedBBFGridOrderChart_centered_sub_bulk_tsum_norm_le_of_point
    Γ (cap := cap) τ hτ e κ ρ s cg (c₁ / cg) P hκ hρ hs hcg hΛ hP ζ hζ J
    hTranslate L R hGram hL hR hLine hPoint' b b' v hBulkSmall hreserve
  let du r := order b u r - order b v r
  let dv r := order b v r - order b' v r
  change Summable (fun r => ‖du r‖) at hu
  change Summable (fun r => ‖dv r‖) at hv
  have he (r : ℕ) : order b u r - order b' v r = du r + dv r := by
    dsimp only [du, dv]
    abel
  simp only [he]
  refine ⟨(hu.add hv).of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => norm_add_le _ _), ?_⟩
  rw [hu.of_norm.tsum_add hv.of_norm]
  exact (norm_add_le _ _).trans (add_le_add hSource hBulk)

/-- At one stopped physical shell, add the joint response to the planar
defect and put the forcing in the next shell's word-budget units. -/
theorem sourcedBBFGridOrderChart_physicalScaledComparison_of_bounds_of_physicalGram
    (T : RGTorusShape) (D : AdaptedInfraredCutoffData) (j cap : ℕ)
    {κ ρ c₁ cg H I lo cΓ a K Cp : ℝ} (hc₁ : 0 < c₁) (hcg : 0 < cg)
    (hH : 1 ≤ H) (hlo : 0 < lo)
    (hI : 1 ≤ I) (hcΓ : 0 < cΓ) (hShape : rgTorusShapeNorm T ≤ H) (hInv : ‖jetAdaptedMomentumInverse D‖ ≤ I)
    (hStop : lo ≤ (T.scale : ℝ) * infraredScale D.shell j)
    (hCost : cg = lastMode_physicalShellGramCost H I lo c₁ cΓ)
    (ha : 0 < a) (hCp : 0 ≤ Cp) (hK : κ + a * Real.sqrt (Real.sqrt 2) ≤ K)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hShell : SourceRGShellBounds D j K c₁ cΓ g)
    (hPoint : ∀ (l r : JetLeg) (x : ℤ × ℤ),
      ‖(sourceRGShellPairing D g).value (l, x) (r, 0)‖ *
        jetKernelOneStepLineWeight K (infraredScale D.shell j) x ≤
          Cp * (infraredScale D.shell j) ^ (1 + (l.2.order + r.2.order)))
    (ζ : ℂ) (hζ : ζ ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cg / ρ) ≤ 1)
    {c cBulk cPlane E A M w : ℝ} (hc : 0 ≤ c) (hcBulk : c ≤ cBulk) (hcPlane : c ≤ cPlane)
    (hE : 0 ≤ E) (hA : 0 ≤ A) (hM : 0 ≤ M) (hw : 0 ≤ w)
    (hMass : w ≤ (7 / 3 : ℝ) ^ j * M) :
    let Γ := torusFirstStepModePeriodLattice T
    let s := infraredScale D.shell j
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let N : ℝ := T.scale
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    let P := (Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha)
    let Λ := c₁ / cg
    ∀ {m : ℕ} (e : Fin m → (ℤ × ℤ) ⧸ Γ) (b b' bR : FiniteVolumeJetChart Γ)
      (u v vR : SourcedJetChart Γ) (κ' : ℝ) (plane : ℕ → SourcedJetChart Γ),
    Λ * max ‖b‖ ‖b'‖ + s ^ 2 * P * max ‖u‖ ‖v‖ ≤ 1 →
    ‖b - b'‖ ≤ E * Real.exp (-cBulk * Real.sqrt (N * s)) → ‖v‖ ≤ w →
    finiteVolumeJetChartDecode Γ κ ρ s b' = finiteVolumeJetChartDecode Γ κ' ρ s bR →
    sourcedJetChartDecode Γ e 2 κ ρ s v = sourcedJetChartDecode Γ e 2 κ' ρ s vR →
    let order (r : ℕ) := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ J
        (fun i => if a i then .sourced m e u else .bulk b)
    let reserved (r : ℕ) := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      ∑ d : Fin (r + 1) → Fin cap,
        sourcedBBFReservedColorChartSum Γ τ e κ κ' ρ s cg hρ hs ζ J
          (fun i => (d i).val) (fun i => if a i then .sourced m e vR else .bulk bR)
    Summable (fun r => ‖reserved r‖) → Summable (fun r => ‖plane r‖) →
    ‖(∑' r, reserved r) - ∑' r, plane r‖ ≤ A * Real.exp (-cPlane * Real.sqrt (N * s)) * w →
    Summable (fun r => ‖order r‖) ∧
      ‖(∑' r, order r) - ∑' r, plane r‖ ≤ 8 * ‖u - v‖ + (7 / 3 : ℝ) ^ (j + 1) *
        (((2 * Λ * E + A) * M) * Real.exp (-c * Real.sqrt (N * infraredScale D.shell (j + 1)))) := by
  intro Γ s hs N J P Λ m e b b' bR u v vR κ' plane
    hSmall hBulk hV hBD hVD order reserved hReserved hPlane hDefect
  obtain ⟨hDelta, hResponse⟩ := sourcedBBFGridOrderChart_physical_sub_tsum_norm_le_of_joint_point_of_physicalGram
    T D j cap hc₁ hcg hH hI hlo hcΓ hShape hInv hStop hCost ha hCp hK hκ hρ τ hτ g hShell hPoint
    ζ hζ hreserve e b b' u v hSmall
  have hΛ : 0 ≤ Λ := div_nonneg hc₁.le hcg.le
  have hResponse' := hResponse.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV
      (mul_nonneg hΛ (norm_nonneg (b - b')))) (by norm_num : (0 : ℝ) ≤ 2)))
  obtain ⟨hOrder, _, hError⟩ := sourcedBBFGridOrderChart_sub_planar_tsum_norm_le_of_reservedComparison
    Γ τ e κ κ' ρ s cg hρ hs ζ J b b' bR u v vR hBD hVD cap plane
    (6 * ‖u - v‖ + 2 * (Λ * ‖b - b'‖ * w)) (A * Real.exp (-cPlane * Real.sqrt (N * s)) * w)
    hReserved hPlane hDelta hResponse' hDefect
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hForce := sourcedChart_scaledForcing_le_of_bulk_and_planar D.shell j
    hN hc hcBulk hcPlane hΛ hE hA hM hw hBulk hMass
  refine ⟨hOrder, hError.trans ?_⟩
  rw [add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)) hForce

end TiltedIsing.Impl.RG.Packet3
