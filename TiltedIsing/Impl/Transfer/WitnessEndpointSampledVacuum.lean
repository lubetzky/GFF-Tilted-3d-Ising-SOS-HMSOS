-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledChartHistory
public import TiltedIsing.Impl.Transfer.WitnessEndpointShellGridMarkedBBF
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumCompleteWords
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledChartHistory
import TiltedIsing.Impl.Transfer.WitnessEndpointBareScalarQuotient
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-! # Field-free terms of the sampled marked shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The active endpoint logarithm is the outgoing projection of the signed
BBF polynomial on unrestricted site words. Covariance support permits
the incoming representatives to agree only on the active fields
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledMarkedOrder_eq_projectedBBF_of_siteWords
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) {n d : ℕ} {X I : Type*} [Fintype I]
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (leg : Fin n → FiniteVolumeBBFGridLeg Γ)
    (active : ℕ → Finset (Fin d)) (t : ℕ → ℂ)
    (correction : ℕ → Algebra d) (Z₀ Q₀ : Algebra d)
    (word : I → List X) (c m : I → ℂ) (black : X → Bool) (b w : X → Fin n)
    (heven : ∀ i, Even (word i).length) (j : ℕ) (U Q : Algebra d)
    (hactive : active (j + 1) ⊆ active j)
    (hsupport : ∀ i, i ∉ active j →
      g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)) = 0) :
    let C k := Matrix.diagonal (fun i => g k (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let P := t j • finiteVolumeActiveModeProjection (active (j + 1))
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀ Q₀
    let F := firstStepGaussianLinearGeneratorMap
      (fun i l => finiteVolumeBBFGridBlack Γ τ (leg i) (grid l))
      (fun i l => finiteVolumeBBFGridWhite Γ τ (leg i) (grid l))
    let v x := if black x then blackVector (b x) else whiteVector (w x)
    let node i := ((word i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod
    U = ExteriorAlgebra.map F (∑ i, c i • node i) →
    Q = ExteriorAlgebra.map F (∑ i, m i • node i) →
    E j Q = E j (R j) →
    let Cq := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (g j) (leg i) (leg l)
    ∀ r : ℕ,
    let K (u : Fin (r + 1) → I) :=
      let words := word ∘ u
      let label := firstTreeInputSlotLabel words
      finiteVolumeBBFWordPolynomial Cq (firstTreeInputWordFamily words)
        (black ∘ label) (b ∘ label) (w ∘ label) ((((t j • LinearMap.id).comp F) ∘ v) ∘ label)
    deriv (fun z : ℂ => finiteVolumeBBFGridLogCoefficient (C j) P
      (E j U + z • E j (R j)) (r + 1)) 0 =
      E (j + 1) ((((r + 1).factorial : ℂ)⁻¹) • ∑ u, ∑ i : Fin (r + 1),
        (∏ k, if k = i then m (u k) else c (u k)) • K u) := by
  intro C E P R F v node hU hQ hR Cq r K
  let L (z : ℂ) := finiteVolumeBBFGridLogCoefficient (C j) (t j • LinearMap.id)
    (U + z • Q) (r + 1)
  let Lactive (z : ℂ) := finiteVolumeBBFGridLogCoefficient (C j) P
    (E j U + z • E j (R j)) (r + 1)
  let project := (E (j + 1)).toLinearMap.toContinuousLinearMap
  have hpoint (z : ℂ) : project (L z) = Lactive z := by
    have h := sampledGridLog_project (active j) (active (j + 1)) hactive
      (fun i => g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i))) hsupport
      (t j) (U + z • Q) (r + 1)
    change E (j + 1) (L z) = finiteVolumeBBFGridLogCoefficient (C j) P
      (E j (U + z • Q)) (r + 1) at h
    rw [map_add, map_smul, hR] at h
    exact h
  have hd : HasDerivAt (fun z : ℂ => finiteVolumeBBFGridLogCoefficient (C j)
      (t j • LinearMap.id) (ExteriorAlgebra.map F (∑ i, c i • node i) +
        z • ExteriorAlgebra.map F (∑ i, m i • node i)) (r + 1))
      (((r + 1).factorial : ℂ)⁻¹ • ∑ u, ∑ i : Fin (r + 1),
        (∏ k, if k = i then m (u k) else c (u k)) • K u) 0 :=
    witnessEndpoint_shellGridLogOrder_hasDerivAt_markedBBF Γ τ hτ (g j) grid leg
      (t j • LinearMap.id) word c m black b w heven r
  rw [← hU, ← hQ] at hd
  have hd' := project.hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun z => project (L z)) _ 0 at hd'
  rw [show (fun z => project (L z)) = Lactive from funext hpoint] at hd'
  exact hd'.deriv

set_option backward.isDefEq.respectTransparency false in
/-- The scalar increment of the full sampled shell is the sum of the
signed singleton-marked BBF terms with no surviving fields. The chart's
common scalar factor cancels in the quotient. The site representatives
are read before imposing the active-mode restrictions. A summable bound
on the absolute sum at each order bounds the increment and proves
absolute summability of the scalar readouts (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledScalar_of_vacuumMajorant
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) {n d : ℕ} {X I : Type*} [Fintype I]
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (leg : Fin n → FiniteVolumeBBFGridLeg Γ)
    (active : ℕ → Finset (Fin d)) (t : ℕ → ℂ)
    (correction : ℕ → Algebra d) (Z₀ Q₀ : Algebra d)
    (word : I → List X) (c m : I → ℂ) (black : X → Bool) (b w : X → Fin n)
    (heven : ∀ i, Even (word i).length) (j : ℕ) (U Q : Algebra d)
    (hactive : active (j + 1) ⊆ active j)
    (hsupport : ∀ i, i ∉ active j →
      g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)) = 0) :
    let C k := Matrix.diagonal (fun i => g k (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let P := t j • finiteVolumeActiveModeProjection (active (j + 1))
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀ Q₀
    let F := firstStepGaussianLinearGeneratorMap
      (fun i l => finiteVolumeBBFGridBlack Γ τ (leg i) (grid l))
      (fun i l => finiteVolumeBBFGridWhite Γ τ (leg i) (grid l))
    let v x := if black x then blackVector (b x) else whiteVector (w x)
    let node i := ((word i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod
    U = ExteriorAlgebra.map F (∑ i, c i • node i) →
    Q = ExteriorAlgebra.map F (∑ i, m i • node i) →
    E j Q = E j (R j) →
    Commute (E j U) (E j (R j)) →
    let f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀
    let X := Z j * IsNilpotent.exp (correction j)
    let H := finiteVolumeShellMoment (C j) LinearMap.id f
    IsUnit (H X) →
    ∀ μ : ℂ, μ ≠ 0 → E j X = μ • NormedSpace.exp (E j U) →
    Summable (fun r => ‖grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient (C j) P (E j U) r)‖) →
    let Cq := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (g j) (leg i) (leg l)
    let K r (u : Fin (r + 1) → I) :=
      let words := word ∘ u
      let label := firstTreeInputSlotLabel words
      let a := firstTreeInputWordFamily words
      let role := firstTreeChoiceRole (black ∘ label) Finset.univ
      let ext := firstTreeRoleCount role .external
      let pairs := firstTreeRoleCount role .fastBlack
      if h : firstTreeRoleCount role .fastWhite = pairs then
        let σ := firstTreeBalancedRoleEnum role h
        renormalizedVertexCumulant (firstTreeOccurrenceRelabel a σ)
          (Cq.submatrix (fun i => b (label (σ (Fin.castAdd ext (Fin.castAdd pairs i)))))
            (fun i => w (label (σ (Fin.castAdd ext (Fin.natAdd pairs i))))))
      else 0
    let A r (u : Fin (r + 1) → I) (i : Fin (r + 1)) :=
      (∏ k, if k = i then m (u k) else c (u k)) * K r u
    let V r := (((r + 1).factorial : ℂ)⁻¹) * ∑ u, ∑ i, A r u i
    let Λ r := (((r + 1).factorial : ℝ)⁻¹) * ∑ u, ∑ i, ‖A r u i‖
    ∀ (M : ℕ → ℝ), Summable M → (∀ r, Λ r ≤ M r) →
    let lift := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod f)
    let increment := grassmannScalarPart d (witnessEndpointGaussianStep (C j) lift (lift X) (R j))
    increment = (∑' r, V r) ∧ ‖increment‖ ≤ (∑' r, M r) ∧
      Summable (fun r : ℕ => ‖grassmannScalarPart d
        (deriv (fun z : ℂ => finiteVolumeBBFGridLogCoefficient (C j) P
          (E j U + z • E j (R j)) (r + 1)) 0)‖) := by
  intro C E P R F v node hU hQ hR hcomm f Z X H hunit μ hμ hchart hlog Cq K A V Λ M hM hmajor lift increment
  let G := finiteVolumeShellMoment (C j) LinearMap.id P
  obtain ⟨_, _, hscalar⟩ := witnessEndpoint_activeCausalStep_of_supportedCovariance
    (active j) (active (j + 1)) hactive
    (fun i => g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i))) hsupport
    (t j) X (R j) hunit
  have hproj : E (j + 1) (H X) = G (E j X) :=
    projectedShellMoment_eq_of_subset (active j) (active (j + 1)) hactive
      (fun i => g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i))) hsupport (t j) X
  have hlinear (u : ℂ) (Y : Algebra d) : G (u • Y) = u • G Y := by
    simp only [G, finiteVolumeShellMoment, map_smul]
  have hunitActive := hunit.map (E (j + 1))
  change IsUnit (E (j + 1) (H X)) at hunitActive
  rw [hproj, hchart, hlinear, Algebra.smul_def] at hunitActive
  have hcentral : Commute (algebraMap ℂ (Algebra d) μ) (G (NormedSpace.exp (E j U))) :=
    Algebra.commutes μ _
  have hunitExp := (hcentral.isUnit_mul_iff.mp hunitActive).2
  have hquot : increment = grassmannScalarPart d
      (Ring.inverse (G (NormedSpace.exp (E j U))) *
        G (NormedSpace.exp (E j U) * E j (R j))) := by
    have hfull : witnessEndpointGaussianStep (C j) lift (lift X) (R j) =
        Ring.inverse (H X) * H (R j * X) := by
      simp only [lift, witnessEndpointGaussianStep, H, finiteVolumeShellMoment, ← map_mul]
    change grassmannScalarPart d (witnessEndpointGaussianStep (C j) lift (lift X) (R j)) = _
    rw [hfull, hscalar]
    change grassmannScalarPart d (Ring.inverse (G (E j X)) * G (E j (R j) * E j X)) = _
    have hu := (isUnit_iff_ne_zero.mpr hμ).map (algebraMap ℂ (Algebra d))
    rw [hchart, mul_smul_comm, hlinear, hlinear, Algebra.smul_def, Algebra.smul_def,
      Ring.inverse_mul (Or.inl hu), mul_assoc, Ring.inverse_mul_cancel_left _ _ hu,
      hcomm.exp_left.eq]
  have hcoeff (r : ℕ) :
      grassmannScalarPart d
        (deriv (fun z : ℂ => finiteVolumeBBFGridLogCoefficient (C j) P
          (E j U + z • E j (R j)) (r + 1)) 0) = V r := by
    rw [witnessEndpoint_sampledMarkedOrder_eq_projectedBBF_of_siteWords Γ τ hτ g grid leg
      active t correction Z₀ Q₀ word c m black b w heven j U Q hactive hsupport hU hQ hR r,
      grassmannScalarPart_exteriorMap]
    simp only [map_smul, map_sum, smul_eq_mul, V, A]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => congrArg
      (fun z : ℂ => (∏ k, if k = i then m (u k) else c (u k)) * z)
      (witnessLastMode_wordVacuum_eq_fullSelection _ _ ?_ _ _ _ _)
    exact firstTreeInputWordFamily_even (word ∘ u) (fun k => heven (u k))
  have hbound (r : ℕ) : ‖V r‖ ≤ M r := by
    refine (show ‖V r‖ ≤ Λ r from ?_).trans (hmajor r)
    dsimp only [V, Λ]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)) (by positivity)
  have hs : Summable (fun r => ‖V r‖) :=
    hM.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  have heq := witnessEndpoint_shellQuotient_scalar_eq_tsum_gridLog_of_summable
    (C j) P (E j U) (E j (R j)) hcomm hunitExp hlog
  simp only [hcoeff] at heq
  have hincrement : increment = ∑' r, V r := hquot.trans (heq hs)
  rw [hincrement]
  exact ⟨rfl, (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hbound hM),
    by simpa only [hcoeff] using hs⟩

end TiltedIsing.Impl.Transfer
