-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRootClusterReadout
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumChartScalar
import all TiltedIsing.Impl.Transfer.WitnessEndpointBareMixedComparison
import TiltedIsing.Impl.Transfer.WitnessGridChartProjectedHistory
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
import TiltedIsing.Impl.Transfer.WitnessEndpointCausalActiveHistory
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import TiltedIsing.Impl.Transfer.WitnessEndpointShellGridMarkedResummation
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Tactic

/-! # The actual one-shell marked recursion in the anchored norm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Even complete inputs lose an equal number of black and white
slots. Their signed retained rows therefore vanish in every odd output
degree, so the next shell can use the same site-word representation. -/
theorem witnessEndpoint_sampledRetainedCoefficients_eq_zero_of_odd
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (t : ℂ)
    (i : FiniteVolumeBBFSiteWordIndex Γ n) (hi : ¬ Even (i.1.val + 2)) :
    witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c mark t i = 0 := by
  unfold witnessEndpointSampledRetainedCoefficients
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro root _
  apply Finset.sum_eq_zero
  intro a _
  let f (j : Fin (r + 1)) := (a.1 j).1.val + 2
  let slot := jetKernelOneStepInputEnum f
  let coord k := finiteVolumeBBFSiteWordCoordinates Γ _ (a.1 (slot.symm k).1).2 (slot.symm k).2
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let role := firstTreeChoiceRole (black ∘ coord)
    ((Finset.univ.sigma a.2).map slot.toEmbedding)ᶜ
  let k := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  unfold witnessEndpointSampledRetainedRow
  by_cases he : ∀ j, Even (f j)
  · rw [dite_eq_left he]
    by_cases hk : k = 0 ∨ 2 * n < k
    · rw [dite_eq_left hk]
      rfl
    rw [dite_eq_right hk]
    by_cases hb : firstTreeRoleCount role .fastWhite = q
    · rw [dite_eq_left hb, Option.elim_some]
      apply ite_eq_right
      intro h
      subst i
      have hlen : k - 2 + 2 = k := by
        have hEven := sampledRetainedExternal_even f role hb he
        obtain ⟨d, hd⟩ := hEven
        omega
      apply hi
      change Even (k - 2 + 2)
      rw [hlen]
      exact sampledRetainedExternal_even f role hb he
    · rw [dite_eq_right hb]
      rfl
  · rw [dite_eq_right he]
    rfl

/-- A site word has zero colour charge exactly when its black and
white degree counts agree. -/
theorem witnessEndpoint_siteWordColourCharge_eq_zero_iff
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (i : FiniteVolumeBBFSiteWordIndex Γ d) :
    witnessEndpointSiteWordColourCharge Γ i = 0 ↔ InfraredBalancedLabels i.2.1 := by
  unfold witnessEndpointSiteWordColourCharge InfraredBalancedLabels
  have hlabel (j : Fin (i.1.val + 2)) :
      (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 j).1.1 = i.2.1 j := rfl
  simp only [hlabel, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
  have hf : (Finset.univ.filter (fun j => ¬(i.2.1 j).val % 2 = 0)) =
      Finset.univ.filter (fun j => (i.2.1 j).val % 2 = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hf]
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The outgoing representative of the actual endpoint is the sum of
the signed retained rows. The scalar series is absolutely summable
by the vacuum estimate for the incoming chart, and both readouts use
the same normalized unmarked step (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledActiveStep_of_actualChart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) {n d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (active : ℕ → Finset (Fin d)) (t : ℕ → ℂ)
    (correction : ℕ → Algebra d) (Z₀ Q₀ : Algebra d)
    (u : FiniteVolumeJetChart Γ) (hu : WitnessGridChartBalanced u)
    (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hodd : ∀ i : FiniteVolumeBBFSiteWordIndex Γ d, ¬ Even (i.1.val + 2) → m i = 0)
    (j : ℕ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    (hretained : ‖t j / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt cGram / ρ) ≤ 1)
    (anchor : Q[Γ]) (hsmall : Λ / 2 * ‖u‖ < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H)
    (hactive : active (j + 1) ⊆ active j)
    (hsupport : ∀ i, i ∉ active j →
      g j (grid i).1 (finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist p θ) (grid i)) = 0) :
    let τ := finiteVolumeBBFFlavorTwist p θ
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
    let U := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u
    let Q := ExteriorAlgebra.map F (∑ i, m i • node i)
    E j Q = E j (R j) →
    Commute (E j U) (E j (R j)) →
    let f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀
    let X := Z j * IsNilpotent.exp (correction j)
    let moment := finiteVolumeShellMoment (C j) LinearMap.id f
    IsUnit (moment X) →
    ∀ μ : ℂ, μ ≠ 0 → E j X = μ • NormedSpace.exp (E j U) →
    Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient (C j) P (E j U) r‖) →
    let J := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let c := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ s u (d := d)
    let Cq := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (g j) (site i) (site l)
    let coeff r i := witnessEndpointSampledRetainedCoefficients Γ Cq idx idx (r := r) c m (t j) i
    let outgoing i := ∑' r : ℕ, coeff r i
    let node' (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      ((word i).map (fun x => ExteriorAlgebra.ι ℂ (F (v x)))).prod
    let W (s' : ℝ) (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s' anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    let M := ∑ i, W s i * ‖m i‖
    let x := Λ * ‖u‖ / 2
    (E (j + 1) (R (j + 1)) = E (j + 1) (∑ i, outgoing i • node' i) ∧
      (∑ i, W (s / 2) i * ‖outgoing i‖) ≤ (4 * (‖t j / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ) ^ 2) * M + 2 * M * x / (1 - x)) ∧
    (∀ i, ¬ Even (i.1.val + 2) → outgoing i = 0) ∧
    ((∀ i, m i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) →
      ∀ i, outgoing i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) := by
  intro τ C E P R word black idx F v node U Q hR hcomm f Z X moment hunit μ hμ hchart
    hlog J hline hJ hA hB c Cq coeff outgoing node' W M x
  have hτ (w x) : ‖τ w x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hU : U = ExteriorAlgebra.map F (∑ i, c i • node i) := by
    have h := chartPolynomial_eq_mixedSiteWords Γ p θ hθ grid κ ρ s hρ hs u hu
    change U = _ at h
    rw [h, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hv (x : JetLeg × Q[Γ]) :
        F (v x) = finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2 := by
      simpa only [F, v, idx, black, decide_eq_true_eq] using
        finiteVolumeBBFSiteField_eq_fourierGenerator Γ τ grid site x
    simp only [node, map_smul, map_list_prod, List.map_map, Function.comp_def,
      ExteriorAlgebra.map_apply_ι, hv]
    rfl
  have hcZero (i : FiniteVolumeBBFSiteWordIndex Γ d) (hbal : ¬ InfraredBalancedLabels i.2.1) :
      c i = 0 := by
    have hz := (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs u).mp hu
      i.1.val (fun l => (i.2.1 l, i.2.2.1 l)) hbal i.2.2.2.1
    simp only [c, witnessEndpointSampledOrdinaryCoefficient, finiteVolumeBBFSiteWordCoefficient,
      hz, zero_mul, mul_zero]
  have hcOdd (i : FiniteVolumeBBFSiteWordIndex Γ d) (hi : ¬ Even (i.1.val + 2)) :
      c i = 0 := by
    apply hcZero
    intro hb
    obtain ⟨k, hk⟩ := infraredBalancedLabels_even i.2.1 hb
    exact hi ⟨k, by omega⟩
  let V := E j U
  let K := E j (R j)
  let mark r := deriv (fun z : ℂ => finiteVolumeBBFGridLogCoefficient (C j) P
    (V + z • K) (r + 1)) 0
  let scalar := (grassmannScalarPart d).toContinuousLinearMap
  have hvac : Summable (fun r => ‖grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) P V r)‖) :=
    (hlog.mul_left ‖scalar‖).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun r => scalar.le_opNorm (finiteVolumeBBFGridLogCoefficient (C j) P V r))
  have hscalar : Summable (fun r : ℕ => ‖grassmannScalarPart d (mark r)‖) :=
    (witnessEndpoint_sampledScalar_le_of_chart Γ p θ hθ g grid site active t correction
      Z₀ Q₀ u hu m hodd j κ ρ s cGram Λ hκ hρ hs hc hΛ hreserve anchor hsmall A B
      hactive hsupport hR hcomm hunit μ hμ hchart hvac hline hJ hA hB).2
  have hx : Λ * ‖u‖ / 2 < 1 := by
    rwa [show Λ * ‖u‖ / 2 = Λ / 2 * ‖u‖ by ring]
  have hParity (i : FiniteVolumeBBFSiteWordIndex Γ d) (hi : ¬ Even (i.1.val + 2)) :
      outgoing i = 0 := by
    simp only [outgoing, coeff, witnessEndpoint_sampledRetainedCoefficients_eq_zero_of_odd
      Γ Cq idx c m (t j) i hi, tsum_zero]
  have hCharge (hmCharge : ∀ i, m i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0)
      (i : FiniteVolumeBBFSiteWordIndex Γ d) (hi : outgoing i ≠ 0) :
      witnessEndpointSiteWordColourCharge Γ i = 0 := by
    have hcCharge (k : FiniteVolumeBBFSiteWordIndex Γ d) (hk : c k ≠ 0) :
        witnessEndpointSiteWordColourCharge Γ k = 0 :=
      (witnessEndpoint_siteWordColourCharge_eq_zero_iff Γ k).mpr
        (not_not.mp (fun h => hk (hcZero k h)))
    by_contra hq
    apply hi
    simp only [outgoing, coeff, witnessEndpoint_sampledRetainedCoefficients_eq_zero_of_colourCharge
      Γ Cq idx idx c m hcCharge hmCharge (t j) i hq, tsum_zero]
  refine ⟨?_, hParity, hCharge⟩
  refine witnessEndpoint_sampledActiveStep_of_chart Γ τ hτ g grid site active t correction
    Z₀ Q₀ c m hcOdd hodd j U Q hactive hsupport u κ ρ s cGram Λ hκ hρ hs hc hΛ
    hretained anchor A B hline hJ hA hB rfl hx hU rfl hR hscalar ?_
  intro hmark
  let G := finiteVolumeShellMoment (C j) LinearMap.id P
  let full := Ring.inverse (moment X) * moment (R j * X)
  let step := Ring.inverse (G (E j X)) * G (K * E j X)
  have hP :=
    witnessEndpoint_activeCausalStep_of_supportedCovariance (active j) (active (j + 1))
      hactive (fun i => g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
      hsupport (t j) X (R j) hunit
  have hout : E (j + 1) (R (j + 1)) = step - grassmannScalarPart d step • 1 := by
    have ha : E (j + 1) full = step := hP.2.1
    have hb : grassmannScalarPart d full = grassmannScalarPart d step := hP.2.2
    dsimp only [R] at ⊢
    rw [witnessEndpointScalarFreeHistory]
    change E (j + 1) (_ - grassmannScalarPart d _ • 1) = _
    have hfull :
        witnessEndpointGaussianStep (C j)
          (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod f))
          (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod f) X)
          (R j) = full := by
      simp only [full, witnessEndpointGaussianStep, moment, finiteVolumeShellMoment, ← map_mul]
    rw [hfull, map_sub, map_smul, map_one, ha, hb]
  have hproj : E (j + 1) (moment X) = G (E j X) :=
    projectedShellMoment_eq_of_subset (active j) (active (j + 1)) hactive
      (fun i => g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i))) hsupport (t j) X
  have hlinear (z : ℂ) (Y : Algebra d) : G (z • Y) = z • G Y := by
    simp only [G, finiteVolumeShellMoment, map_smul]
  have hu' := hunit.map (E (j + 1))
  change IsUnit (E (j + 1) (moment X)) at hu'
  rw [hproj, hchart, hlinear, Algebra.smul_def] at hu'
  have hcentral : Commute (algebraMap ℂ (Algebra d) μ) (G (NormedSpace.exp V)) :=
    Algebra.commutes μ _
  have hunitExp : IsUnit (G (NormedSpace.exp V)) := (hcentral.isUnit_mul_iff.mp hu').2
  have hV : GrassmannEven V := by
    have he := (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ s hρ hs u hu).1
    rw [grassmannEven_iff_parityMap] at he ⊢
    change parityMap _ (ExteriorAlgebra.map _ U) = _
    rw [parityMap_exteriorMap, he]
  have hstep : step = ∑' r : ℕ, mark r := by
    have hu₀ := (isUnit_iff_ne_zero.mpr hμ).map (algebraMap ℂ (Algebra d))
    have hcancel : step = Ring.inverse (G (NormedSpace.exp V)) * G (NormedSpace.exp V * K) := by
      dsimp only [step]
      rw [hchart, mul_smul_comm, hlinear, hlinear, Algebra.smul_def, Algebra.smul_def,
        Ring.inverse_mul (Or.inl hu₀), mul_assoc, Ring.inverse_mul_cancel_left _ _ hu₀,
        hcomm.exp_left.eq]
    exact hcancel.trans (witnessEndpoint_shellQuotient_eq_tsum_gridLog_of_summable
      (C j) P V K hV hcomm hunitExp hlog hmark)
  exact hout.trans (congrArg (fun Y => Y - grassmannScalarPart d Y • 1) hstep)

end TiltedIsing.Impl.Transfer
