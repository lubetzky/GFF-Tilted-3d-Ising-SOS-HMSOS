-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRootClusterSeries
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledMarkedSeries
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # A representative of the next endpoint on the actual sampled history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical ENNReal InnerProductSpace FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Summing the disjoint colour sectors recovers precisely the
anchored weighted norm of the incoming site coefficients. The same
expression at half scale measures the outgoing coefficients. -/
theorem witnessEndpoint_sampledRootClusterColourMass_sum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (κ ρ s : ℝ) (anchor : Q[Γ]) :
    (∑ z, witnessEndpointSampledRootClusterColourMass Γ m κ ρ s anchor z) =
      ∑ i : FiniteVolumeBBFSiteWordIndex Γ d,
        witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor (i.1.val + 2)
          (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2) * ‖m i‖ := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  let weight (b : Fin (j.val + 2) → Bool) (y : Fin (j.val + 2) → JetLeg × Q[Γ]) :=
    ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor (fun i => (y i).2))) *
      ‖witnessEndpointRescaledVacuumRow s ρ
        (fun α x => if ∀ i, decide ((α i).1.val % 2 = 0) = b i then
          m ⟨j, (finiteVolumeBBFSiteWordCoordinates Γ j).symm (fun i => (α i, x i))⟩ else 0)
        (fun i => (y i).1) (fun i => (y i).2)‖
  change (∑ b, ∑ y, weight b y) = _
  rw [Finset.sum_comm (f := weight)]
  refine Fintype.sum_equiv (finiteVolumeBBFSiteWordCoordinates Γ j).symm _ _ fun y => ?_
  let b (i : Fin (j.val + 2)) := decide ((y i).1.1.val % 2 = 0)
  rw [Finset.sum_eq_single b]
  · simp only [weight, witnessEndpointSampledRetainedAnchorWeight, Equiv.apply_symm_apply,
      witnessEndpointRescaledVacuumRow, b, eq_self, forall_const, ite_true, norm_mul]
    ring
  · intro b' _ hb'
    have hf : ¬ ∀ i, decide ((y i).1.1.val % 2 = 0) = b' i := by
      intro h
      exact hb' (funext h).symm
    simp only [weight, witnessEndpointRescaledVacuumRow, hf, ite_false, mul_zero, norm_zero]
  · exact fun hn => (hn (Finset.mem_univ b)).elim

set_option backward.isDefEq.respectTransparency false in
/-- Given the scalar series and the active shell resummation on the same
history, the absolutely summed retained coefficients represent the next
actual endpoint and obey the anchored norm estimate at half scale
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledActiveStep_of_chart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) {n d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (active : ℕ → Finset (Fin d)) (t : ℕ → ℂ)
    (correction : ℕ → Algebra d) (Z₀ Q₀ : Algebra d)
    (c m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hc : ∀ u, ¬ Even (u.1.val + 2) → c u = 0)
    (hm : ∀ u, ¬ Even (u.1.val + 2) → m u = 0)
    (j : ℕ) (U Q : Algebra d) (hactive : active (j + 1) ⊆ active j)
    (hsupport : ∀ i, i ∉ active j →
      g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)) = 0)
    (chart : FiniteVolumeJetChart Γ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hcGram : 0 < cGram) (hΛ : 0 ≤ Λ)
    (hreserve : ‖t j / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt cGram / ρ) ≤ 1)
    (anchor : Q[Γ])
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H)
    (hline : ∀ l m, (∑' x, ‖finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cGram * s)
      (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (hGram : ∀ l m, finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cGram * s) l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (hchart : c = witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ s chart)
    (hx : Λ * ‖chart‖ / 2 < 1) :
    let C k := Matrix.diagonal (fun i => g k (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let P := t j • finiteVolumeActiveModeProjection (active (j + 1))
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀ Q₀
    let F := firstStepGaussianLinearGeneratorMap
      (fun i l => finiteVolumeBBFGridBlack Γ τ (site i) (grid l))
      (fun i l => finiteVolumeBBFGridWhite Γ τ (site i) (grid l))
    let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let v x := if black x then blackVector (idx x) else whiteVector (idx x)
    let word := finiteVolumeBBFSiteWord (Γ := Γ) (d := d)
    let node i := ((word i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod
    U = ExteriorAlgebra.map F (∑ i, c i • node i) →
    Q = ExteriorAlgebra.map F (∑ i, m i • node i) →
    E j Q = E j (R j) →
    let Cq := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (g j) (site i) (site l)
    let mark r := deriv (fun z : ℂ => finiteVolumeBBFGridLogCoefficient (C j) P
      (E j U + z • E j (R j)) (r + 1)) 0
    let center (Y : Algebra d) := Y - grassmannScalarPart d Y • 1
    let node' (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      ((word i).map (fun x => ExteriorAlgebra.ι ℂ (F (v x)))).prod
    let coeff (r : ℕ) := witnessEndpointSampledRetainedCoefficients Γ Cq idx idx
      (r := r) c m (t j)
    let W (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s / 2) anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    let M := ∑ i : FiniteVolumeBBFSiteWordIndex Γ d,
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2) * ‖m i‖
    let x := Λ * ‖chart‖ / 2
    Summable (fun r : ℕ => ‖grassmannScalarPart d (mark r)‖) →
    (Summable (fun r : ℕ => ‖mark r‖) →
      E (j + 1) (R (j + 1)) = center (∑' r : ℕ, mark r)) →
    let outgoing i := ∑' r : ℕ, coeff r i
    E (j + 1) (R (j + 1)) = E (j + 1) (∑ i, outgoing i • node' i) ∧
      (∑ i, W i * ‖outgoing i‖) ≤ (4 * (‖t j / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ) ^ 2) * M + 2 * M * x / (1 - x) := by
  intro C E P R F black idx v word node hU hQ hR Cq mark center node' coeff W M x
    hscalar hrec outgoing
  have hread := witnessEndpoint_sampledMarkedSeries_centered_eq_of_chart
    Γ τ hτ g grid site active t correction Z₀ Q₀ c m hc hm j U Q hactive hsupport
    chart κ ρ s cGram Λ hκ hρ hs hcGram hΛ hreserve anchor A B hline hGram hA hB
    hchart hx hU hQ hR
  have hsum : Summable (fun r : ℕ => ‖mark r‖) := hread.1 hscalar
  have heval : (∑' r : ℕ, center (mark r)) = center (mark 0) +
      E (j + 1) (∑ i, (∑' r : ℕ, coeff (r + 1) i) • node' i) := hread.2
  have h0 : center (mark 0) = E (j + 1) (∑ i, coeff 0 i • node' i) :=
    witnessEndpoint_sampledMarkedOrder_centered_eq_coefficients_of_siteWords
      Γ τ hτ g grid site active t correction Z₀ Q₀ c m hc hm j U Q hactive hsupport hU hQ hR 0
  let L : Algebra d →L[ℂ] Algebra d :=
    (LinearMap.id - (grassmannScalarPart d).smulRight (1 : Algebra d)).toContinuousLinearMap
  have hcenter : center (∑' r : ℕ, mark r) = ∑' r : ℕ, center (mark r) :=
    L.map_tsum hsum.of_norm
  obtain ⟨_, hcoeff, hmass⟩ := witnessEndpoint_sampledRootClusterSeries_le_of_chart
    Γ τ hτ (g j) site chart m κ ρ s cGram Λ hκ hρ hs hcGram hΛ (t j) hreserve
    anchor A B (n := d) hline hGram hA hB hx
  simp only [← hchart] at hcoeff hmass
  rw [witnessEndpoint_sampledRootClusterColourMass_sum Γ m κ ρ s anchor] at hmass
  have hshift (i : FiniteVolumeBBFSiteWordIndex Γ d) :
      outgoing i = coeff 0 i + ∑' r : ℕ, coeff (r + 1) i :=
    (hcoeff i).of_norm.tsum_eq_zero_add
  refine ⟨?_, ?_⟩
  · rw [hrec hsum, hcenter, heval, h0, ← map_add]
    simp only [hshift, add_smul, Finset.sum_add_distrib]
  · have hRHS : 0 ≤ (4 * (‖t j / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ) ^ 2) * M + 2 * M * x / (1 - x) := by
      have hM : 0 ≤ M := by
        dsimp only [M]
        apply Finset.sum_nonneg
        intro z _
        unfold witnessEndpointSampledRetainedAnchorWeight
        exact mul_nonneg (mul_nonneg
          (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le)
          (norm_nonneg _)) (norm_nonneg _)
      have hx₀ : 0 ≤ x := by dsimp only [x]; positivity
      have hx₁ : 0 < 1 - x := sub_pos.mpr hx
      positivity
    exact (ENNReal.ofReal_le_ofReal_iff hRHS).mp hmass

end TiltedIsing.Impl.Transfer
