-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRootClusterSectors
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumOrdinaryRows
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumOrdinaryRows
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputMass
import Mathlib.Tactic

/-! # The sampled marked bound with the same norm at consecutive scales -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical ENNReal InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- On the sampled chart, the one-vertex and branching orders use the
same anchored norm for the marked input and the retained output.
The unmarked budgets are supplied by the actual incoming chart
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRootClusterCountedMass_le_of_chart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d m n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (U : FiniteVolumeJetChart Γ) (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (t : ℂ)
    (hreserve : ‖t / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt cGram / ρ) ≤ 1)
    (anchor : Q[Γ])
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) :
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let c := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ s U (d := d)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let W (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s / 2) anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    let M := ∑ z : WitnessEndpointSampledWordColour d,
      witnessEndpointSampledRootClusterColourMass Γ mark κ ρ s anchor z
    ENNReal.ofReal (∑ i, W i *
      ‖witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c mark t i‖) ≤
      ENNReal.ofReal (witnessEndpointSampledOrderFactor r Λ ‖t / (Real.sqrt 2 : ℝ)‖ (Real.sqrt cGram / ρ)) *
      ((r + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal M * (ENNReal.ofReal ‖U‖) ^ r) := by
  intro J hline hJ hA hB c idx C W M
  let N (root i : Fin (r + 1)) (j : Fin (2 * d)) (b : Fin (j.val + 2) → Bool) :=
    if i = root then witnessEndpointSampledRootClusterColourMass Γ mark κ ρ s anchor ⟨j, b⟩
    else finiteVolumeJetChartColorMass Γ U j.val b
  have hmark (z : WitnessEndpointSampledWordColour d) :
      0 ≤ witnessEndpointSampledRootClusterColourMass Γ mark κ ρ s anchor z := by
    unfold witnessEndpointSampledRootClusterColourMass
    exact Finset.sum_nonneg fun _ _ => mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le) (norm_nonneg _)
  have hord (j : Fin (2 * d)) (b : Fin (j.val + 2) → Bool) :
      0 ≤ finiteVolumeJetChartColorMass Γ U j.val b := by
    unfold finiteVolumeJetChartColorMass
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      ite_nonneg (norm_nonneg _) le_rfl
  have hN root i j b : 0 ≤ N root i j b := ite_nonneg (hmark _) (hord _ _)
  have h := witnessEndpoint_sampledRootClusterCountedMass_le_of_spatialBounds Γ τ g site
    c mark κ ρ s cGram Λ hκ hρ hs hc hΛ t hreserve anchor N hN A B (n := n) ?_
  · refine h.trans ?_
    rw [mul_assoc (ENNReal.ofReal (witnessEndpointSampledOrderFactor r Λ ‖t / (Real.sqrt 2 : ℝ)‖ (Real.sqrt cGram / ρ))) ((r + 1 : ℕ) : ℝ≥0∞)]
    apply mul_le_mul_of_nonneg_left _ zero_le
    have hM (root : Fin (r + 1)) :
        (∑ j, ∑ b, ENNReal.ofReal (N root root j b)) = ENNReal.ofReal M := by
      unfold M N
      rw [Fintype.sum_sigma, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Finset.sum_nonneg fun _ _ => hmark _)]
      simp only [ite_true, ENNReal.ofReal_sum_of_nonneg (fun _ _ => hmark _)]
    have hOrd (root i : Fin (r + 1)) (hi : i ≠ root) :
        (∑ j, ∑ b, ENNReal.ofReal (N root i j b)) ≤ ENNReal.ofReal ‖U‖ := by
      have hOrd := ENNReal.ofReal_le_ofReal (witnessEndpoint_sampledOrdinaryColourMass_total_le Γ U d)
      rw [Fintype.sum_sigma, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Finset.sum_nonneg fun _ _ => hord _ _)] at hOrd
      simpa only [N, ite_eq_right hi, ENNReal.ofReal_sum_of_nonneg (fun _ _ => hord _ _)] using hOrd
    have hroot (root : Fin (r + 1)) :
        (∏ i, ∑ j, ∑ b, ENNReal.ofReal (N root i j b)) ≤
          ENNReal.ofReal M * (ENNReal.ofReal ‖U‖) ^ r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root), hM]
      apply mul_le_mul_of_nonneg_left _ zero_le
      calc
        _ ≤ ∏ _ ∈ Finset.univ.erase root, ENNReal.ofReal ‖U‖ :=
          Finset.prod_le_prod fun i hi => hOrd root i (Finset.ne_of_mem_erase hi)
        _ = _ := by simp
    exact (Finset.sum_le_sum fun root _ => hroot root).trans_eq (by simp [nsmul_eq_mul])
  · intro root f e S b f' slot role hb σ a hlen pivot K
    refine ⟨hline, hJ, hA, hB, ?_, ?_, ?_⟩
    · intro i hi α x u
      have h := (witnessEndpoint_sampledOrdinaryRow_pinned_mass Γ τ hτ κ ρ s hρ hs U
        (f i) (hlen i) (b.val i) (b.property.2.2 i)).1 α x u
      simpa only [K, c, ite_eq_right hi] using congrArg norm h
    · intro i hi
      have h := (witnessEndpoint_sampledOrdinaryRow_pinned_mass Γ τ hτ κ ρ s hρ hs U
        (f i) (hlen i) (b.val i) (b.property.2.2 i)).2
      simpa only [K, c, pivot, N, ite_eq_right hi] using h.le
    · have h := sampledRootClusterColourMass_transport Γ mark κ ρ s anchor
        ⟨f root, b.val root⟩ (hlen root)
      simpa only [K, N, ite_true] using h.le

end TiltedIsing.Impl.Transfer
