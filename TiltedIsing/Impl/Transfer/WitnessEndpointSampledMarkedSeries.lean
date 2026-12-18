-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedChartMass

/-! # Summing the marked orders of the actual sampled chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- On the actual incoming active fields, scalar summability suffices for
absolute summability of the full marked series. Its centered sum is the
centered one-vertex order plus the signed sum of the positive branching
rows, with the outgoing active projection applied after evaluation
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledMarkedSeries_centered_eq_of_chart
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
    (Summable (fun r : ℕ => ‖grassmannScalarPart d (mark r)‖) →
      Summable (fun r : ℕ => ‖mark r‖)) ∧
    (∑' r : ℕ, center (mark r)) = center (mark 0) +
      E (j + 1) (∑ i, (∑' r : ℕ, coeff (r + 1) i) • node' i) := by
  intro C E P R F black idx v word node hU hQ hR Cq mark center node' coeff
  have hread (r : ℕ) : center (mark r) = E (j + 1) (∑ i, coeff r i • node' i) :=
    witnessEndpoint_sampledMarkedOrder_centered_eq_coefficients_of_siteWords
      Γ τ hτ g grid site active t correction Z₀ Q₀ c m hc hm j U Q hactive hsupport hU hQ hR r
  let eval (i : FiniteVolumeBBFSiteWordIndex Γ d) := E (j + 1) (node' i)
  obtain ⟨hsum, heval⟩ := (witnessEndpoint_sampledRetainedSeries_le_of_chart
    Γ τ hτ (g j) site chart m κ ρ s cGram Λ hκ hρ hs hcGram hΛ (t j) hreserve
    anchor A B (n := d) hline hGram hA hB hx).2.2.2 eval
  simp only [← hchart] at hsum heval
  have hpos (r : ℕ) : center (mark (r + 1)) = ∑ i, coeff (r + 1) i • eval i := by
    rw [hread, map_sum]
    simp only [map_smul, eval]
  have htail : Summable (fun r : ℕ => ‖center (mark (r + 1))‖) := by
    simpa only [hpos, coeff, Cq, idx] using hsum
  have hnorm : Summable (fun r : ℕ => ‖center (mark r)‖) :=
    (summable_nat_add_iff 1).mp htail
  refine ⟨?_, ?_⟩
  · intro hscalar
    have hsum := hnorm.add (hscalar.mul_right ‖(1 : Algebra d)‖)
    apply hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro r
    calc
      ‖mark r‖ = ‖center (mark r) + grassmannScalarPart d (mark r) • 1‖ := by simp [center]
      _ ≤ ‖center (mark r)‖ + ‖grassmannScalarPart d (mark r)‖ * ‖(1 : Algebra d)‖ :=
        (norm_add_le _ _).trans_eq (congrArg (_ + ·) (norm_smul _ _))
  · rw [hnorm.of_norm.tsum_eq_zero_add]
    congr 1
    simp only [hpos, map_sum, map_smul]
    simpa only [coeff, Cq, idx, eval] using heval

end TiltedIsing.Impl.Transfer
