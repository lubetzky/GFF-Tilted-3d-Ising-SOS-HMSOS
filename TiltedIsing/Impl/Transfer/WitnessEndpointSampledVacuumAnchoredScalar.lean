-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumSiteMass
import Mathlib.Tactic

/-! # Anchored site row bound for the actual sampled scalar increment -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The actual sampled Gaussian quotient has a scalar bound linear in
the anchored marked mass. The physical Gram and line estimates apply
to the unprojected representatives because covariance is supported on the
incoming active modes. The ordinary mass alone controls the geometric
ratio (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledScalar_le_of_anchoredSiteRows
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) {n d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (active : ℕ → Finset (Fin d)) (t : ℕ → ℂ)
    (correction : ℕ → Algebra d) (Z₀ Q₀ : Algebra d)
    (c m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hodd : ∀ i : FiniteVolumeBBFSiteWordIndex Γ d, ¬ Even (i.1.val + 2) → c i = 0 ∧ m i = 0)
    (j : ℕ) (U Q : Algebra d)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    (anchor : Q[Γ]) (ordinary marked : WitnessEndpointSampledWordColour d → ℝ)
    (ho : ∀ x, 0 ≤ ordinary x) (hm : ∀ x, 0 ≤ marked x)
    (hsmall : Λ / 2 * (∑ x, ordinary x) < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H)
    (hactive : active (j + 1) ⊆ active j)
    (hsupport : ∀ i, i ∉ active j →
      g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)) = 0) :
    let C k := Matrix.diagonal (fun i => g k (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let P := t j • finiteVolumeActiveModeProjection (active (j + 1))
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀ Q₀
    let word := finiteVolumeBBFSiteWord (Γ := Γ) (d := d)
    let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let F := firstStepGaussianLinearGeneratorMap
      (fun i l => finiteVolumeBBFGridBlack Γ τ (site i) (grid l))
      (fun i l => finiteVolumeBBFGridWhite Γ τ (site i) (grid l))
    let v x := if black x then blackVector (idx x) else whiteVector (idx x)
    let node i := ((word i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod
    U = ExteriorAlgebra.map F (∑ i, c i • node i) →
    Q = ExteriorAlgebra.map F (∑ i, m i • node i) →
    E j Q = E j (R j) →
    Commute (E j U) (E j (R j)) →
    let f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀
    let X := Z j * IsNilpotent.exp (correction j)
    let moment := finiteVolumeShellMoment (C j) LinearMap.id f
    IsUnit (moment X) →
    ∀ μ : ℂ, μ ≠ 0 → E j X = μ • NormedSpace.exp (E j U) →
    Summable (fun r => ‖grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient (C j) P (E j U) r)‖) →
    let J := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    (∀ (r : ℕ) (root : Fin (r + 1)) (z : Fin (r + 1) → WitnessEndpointSampledWordColour d),
      (∀ i, Even ((z i).1.val + 2)) →
      WitnessEndpointSampledAnchoredRows Γ (fun i => (z i).1) (fun i => (z i).2)
        c m root κ ρ s anchor (fun i => if i = root then marked (z i) else ordinary (z i))) →
    let lift := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod f)
    let increment := grassmannScalarPart d (witnessEndpointGaussianStep (C j) lift (lift X) (R j))
    ‖increment‖ ≤ s ^ 2 * (∑ x, marked x) * (1 - Λ / 2 * (∑ x, ordinary x))⁻¹ ∧
      Summable (fun r : ℕ => ‖grassmannScalarPart d
        (deriv (fun z : ℂ => finiteVolumeBBFGridLogCoefficient (C j) P
          (E j U + z • E j (R j)) (r + 1)) 0)‖) := by
  intro C E P R word black idx F v node hU hQ hR hcomm f Z X moment hunit μ hμ hchart hlog
    J hline hJ hA hB hrows lift increment
  have heven (i : FiniteVolumeBBFSiteWordIndex Γ d) : Even (word i).length := by
    unfold word finiteVolumeBBFSiteWord
    split_ifs with h
    · simpa only [List.length_ofFn] using h
    · exact ⟨0, rfl⟩
  have h := witnessEndpoint_sampledScalar_le_of_colourMass Γ τ hτ g grid site active t
    correction Z₀ Q₀ word c m black idx idx heven j U Q hactive hsupport hU hQ hR hcomm
    hunit μ hμ hchart hlog witnessEndpointSampledWordColour ordinary marked (s ^ 2) (Λ / 2)
    (by positivity) ho hsmall
  refine h ?_
  intro r root z
  have hcolour (u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d) :
      witnessEndpointSampledWordColour ∘ u = z ↔
        ∀ i, ∃ e : (u i).1 = (z i).1,
          ∀ l, black (finiteVolumeBBFSiteWordCoordinates Γ _ (u i).2
            (Fin.cast (congrArg (fun k : Fin (2 * d) => k.val + 2) e.symm) l)) = (z i).2 l := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    exact witnessEndpoint_sampledWordColour_eq_iff (u i) (z i).1 (z i).2
  let fibres := Finset.univ.filter (fun u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d =>
    ∀ i, ∃ e : (u i).1 = (z i).1,
      ∀ l, black (finiteVolumeBBFSiteWordCoordinates Γ _ (u i).2
        (Fin.cast (congrArg (fun k : Fin (2 * d) => k.val + 2) e.symm) l)) = (z i).2 l)
  let N (i : Fin (r + 1)) := if i = root then marked (z i) else ordinary (z i)
  have hN i : 0 ≤ N i := by
    by_cases hi : i = root
    · simpa only [N, hi, ite_true] using hm (z i)
    · simpa only [N, hi, ite_false] using ho (z i)
  have hmass := witnessEndpoint_sampledVacuumSiteMass_le Γ τ (g j) site
    (fun i => (z i).1) (fun i => (z i).2) c m root hodd κ ρ s cGram Λ
    hκ hρ hs hc hΛ hreserve anchor N hN A B hline hJ hA hB (hrows r root z)
  let Cq := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (g j) (site i) (site l)
  let term (u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d) :=
    (∏ i, if i = root then m (u i) else c (u i)) *
      witnessEndpointSampledVacuumCumulant Cq black idx (word ∘ u)
  calc
    _ = ((r + 1).factorial : ℝ)⁻¹ * (∑ u ∈ fibres, ‖term u‖) := by
      apply congrArg (fun S : Finset (Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d) =>
        ((r + 1).factorial : ℝ)⁻¹ * ∑ u ∈ S, ‖term u‖)
      ext u
      simp only [fibres, Finset.mem_filter, Finset.mem_univ, true_and, hcolour]
    _ = ∑ u ∈ fibres, ‖((r + 1).factorial : ℂ)⁻¹ * term u‖ := by
      simp only [norm_mul, norm_inv, Complex.norm_natCast, Finset.mul_sum]
    _ ≤ _ := hmass

end TiltedIsing.Impl.Transfer
