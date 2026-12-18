-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMatchedUnary
public import TiltedIsing.Impl.Reference.W4MarkedWickDep
import all TiltedIsing.Impl.Reference.PlaneCanonicalKinetic
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import TiltedIsing.Impl.Reference.NativeColumnCarry
import all TiltedIsing.Impl.Reference.NativeMarkedContactComparison
import TiltedIsing.Impl.RG.RouteBReferenceRestoredSingleton
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.JetKernelTrimAssembly
import Mathlib.Tactic

/-! # The signed unary Wick fibre for the matched Route B marginal -/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The proper canonical unary contraction reads the same signed plane probes
as the native contraction when the incoming marked marginal has the matched
leaf expansion. The edge factor is applied once, before summing the fibres. -/
theorem routeB_wickFibreValue_unary_hasSum_signedProbes_of_matchedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (j : ℕ) (t : Fin 2) {I : Type} [Countable I]
    (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool) (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 1) → ℝ × ℝ) ℂ) (a : I → ℂ) :
    let D := packet7C3SelectedChart P i
    let d := (nativeDivisor D g j)⁻¹
    let V (l : I) := (a l * d^(deg l / 2)) • (U l).map (fermionRestrict (deg l) 1)
    let z := nativeStepRatio D g
    let G := sourceRGShellPairing D (criticalComplexShells D z true j)
    let α : Fin 2 → Fin 4 := ![jetBlackLabel t, jetWhiteLabel t]
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D t)
    let amp : ℂ := (Real.sqrt ((packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let probe (l : I) (K : NativePositionProperUnarySubset (col l)) :=
      routeBPlaneOutgoingProbe D g w (j+1) amp K.val.colors (K.val.directions (fun _ => dirs l))
        (K.val.coefficient (nativePositionShellGeometryP D g j) 0 (fun _ => dirs l)
          (fun k => ⟨0,k⟩) (fun _ => U l) (fun _ => d) 1)
    ‖z j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
    ∀ {κ ρ σ c₁ cΓ : ℝ} (_S : JetKernelTreeShellControl G κ σ c₁ cΓ)
      (J B : JetKernel D.shell.p),
      0 < κ → 0 < ρ → J.FiniteAt κ ρ σ →
      J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) → J.ReferenceFlavorNeutral →
      (∀ l, 2 ≤ deg l) → (∀ l, Even (deg l)) →
      PlaneLeafSymbolInv D deg col dirs V j (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) J →
      PlaneLabelSizeData D deg dirs V (2 * infraredScale D.shell j) →
      (∀ l, PlaneFlavourNeutral D (col l) ∨ V l = 0) →
      PlaneHintAtDep P i j (fun _ : Fin 1 => deg) (fun _ => col) (fun _ => dirs) (fun _ => V) g 0 0 1 →
      (∀ l (K : NativePositionProperUnarySubset (col l)),
        PlaneHistoryMass D g j K.val 0 (fun _ => dirs l) (fun _ => U l) 1) →
      Summable (fun l => ∑' K, ‖a l * probe l K‖) →
      HasSum (fun l => -(nativeDivisor D g (j+1) * (a l * ∑' K, probe l K)))
        (wickFibreValue G (markedKernel J B) α 0 0) := by
  classical
  intro D d V z G α w amp probe hz hdiv κ ρ σ c₁ cΓ S J B hκ hρ hJ hSupp hNeu
    hDeg hEven hLeaf hSize hFlavor hHint hMass hAbs
  let instV : ∀ (_ : Fin (0 + 1)) (l : I), IsFiniteMeasure (V l).variation :=
    fun _ _ => complexMeasure_isFiniteMeasure_variation _
  let fac (n : ℕ) : ℂ := packet7C3SeedPhysicalFactor D n
  let term (l : I) (K : NativePositionProperUnarySubset (col l)) :=
    planeTerm D g j (m := 0) fac (fun _ => col l) (fun _ => V l)
      (fun _ => dirs l) α 0 0 1 K.val
  have hTerm (l : I) (K : NativePositionProperUnarySubset (col l)) :
      term l K = -(nativeDivisor D g (j+1) * (a l * probe l K)) := by
    let coeff := K.val.coefficient (nativePositionShellGeometryP D g j) 0 (fun _ => dirs l)
      (fun k : Fin 1 => ⟨0,k⟩) (fun _ => U l) (fun _ => d) 1
    let instU : ∀ _ : Fin (0 + 1), IsFiniteMeasure (U l).variation :=
      fun _ => complexMeasure_isFiniteMeasure_variation _
    have hFinite : IsFiniteMeasure coeff.variation := complexMeasure_isFiniteMeasure_variation _
    have H := @routeB_weightedPlaneTerm_eq_signedOutgoingProbe D g j t (a l) hz hdiv
      0 (fun _ => deg l) (fun _ => 1) (fun _ => col l) K.val
      (fun _ => dirs l) (fun k => ⟨0,k⟩) (fun _ => U l) instU (hMass l K)
      (K.val.trim (fun _ => dirs l) (m := 1) le_rfl) hFinite
    simpa only [term, fac, probe, V, d, α, w, amp, Finset.univ_unique, Finset.prod_singleton,
      show ∀ v : Fin 1, v = 0 from fun v => Fin.eq_zero v, ite_true, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul] using H
  have hAbsTerm : Summable (fun l => ∑' K, ‖term l K‖) := by
    have hNorm (l : I) : (∑' K, ‖term l K‖) =
        ‖nativeDivisor D g (j+1)‖ * (∑' K, ‖a l * probe l K‖) := by
      simp only [hTerm, norm_neg, norm_mul, tsum_mul_left]
    exact (hAbs.mul_left _).congr (fun l => (hNorm l).symm)
  have hAbsDep : Summable (fun ℓ : Fin 1 → I => ∑ K :
      {K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)) // 0 < K.pairs},
      ‖planeTerm D g j (m := 0) fac (fun v => col (ℓ v)) (fun v => V (ℓ v))
        (fun v => dirs (ℓ v)) α 0 0 1 K.val‖) := by
    refine (hAbsTerm.comp_injective (Equiv.funUnique (Fin 1) I).injective).congr ?_
    intro ℓ
    have hℓ : ℓ = fun _ => ℓ 0 := funext fun v => congrArg ℓ (Fin.eq_zero v)
    conv_rhs => rw [hℓ]
    rw [Function.comp_apply, show Equiv.funUnique (Fin 1) I ℓ = ℓ 0 from rfl]
    simp only [term, tsum_fintype]
  have hActive (v : Fin 2) : momentumNorm (D.A ((0 : Fin 2 → ℝ × ℝ) v)) <
      2 * infraredScale D.shell j := by
    simp only [Pi.zero_apply, map_zero, momentumNorm, Prod.fst_zero, Prod.snd_zero, zero_pow
      (by decide : 2 ≠ 0), add_zero, Real.sqrt_zero]
    exact mul_pos (by norm_num) (div_pos D.shell.dStar.property (by positivity))
  have hCons : (∑ v, infraredPhysicalMomenta D.shell.p α 0 v) = 0 :=
    diagonalQuadratic_conserves D t 0
  have H := hasSum_branch_labels_self_flav_dep P i z j
    (ι := fun _ : Fin 1 => I) (fun _ => deg) (fun _ => col) (fun _ => dirs) (fun _ => V)
    (hz.trans_lt (by norm_num)) (hU := instV) (fun _ => hDeg) (fun _ => hEven)
    (fun _ => J) S hκ hρ (fun _ => hJ) (fun _ => hSupp) (fun _ => hNeu) fac
    (fun _ => hLeaf) (fun _ => hSize) α 0 hActive hCons g rfl hz
    0 1 one_ne_zero hHint (fun ℓ v => hFlavor (ℓ v)) hAbsDep G rfl
  refine ((Equiv.funUnique (Fin 1) I).symm.hasSum_iff.mpr H).congr_fun ?_
  intro l
  symm
  change (∑ K, term l K) = _
  rw [← tsum_fintype (L := .unconditional _) (f := term l)]
  simp only [hTerm, tsum_neg, tsum_mul_left]

/-- On the shell-zero incoming words of the matched UV run, the proper
unary probes are absolutely summable over word labels and retained
subsets, for either input and output chirality. -/
theorem routeB_selectedNativeUVUnaryProbes_summable_on_matchedSeed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ ball (0 : ℂ) δ → ∀ u w : ℤˣ,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let d := (nativeDivisor D g 0)⁻¹
      let amp : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      let labels := markedUVPositionLabels D u
      let V := markedUVPositionSeed D g u
      ‖nativeStepRatio D g 0‖ ≤ 1/201 →
      Summable (fun l : MarkedUVPositionIndex 1 =>
        ∑' K : NativePositionProperUnarySubset (labels.colors 1 l),
          let dirs : Fin 1 → Fin (labels.degree 1 l) → List (Fin 2) := fun _ _ => []
          ‖routeBPlaneOutgoingProbe D g w 1 amp K.val.colors (K.val.directions dirs)
            (K.val.coefficient (nativePositionShellGeometryP D g 0) 0 dirs (fun k => ⟨0,k⟩)
              (fun _ => V 1 l) (fun _ => d) 1)‖) := by
  classical
  obtain ⟨Γ, cap, hΓ, hCap, hBudget⟩ := routeB_planeProperUnaryProbe_enorm_le_of_inputMass P
  let A := 8 * Real.sqrt Γ
  have hA : 0 < A := by positivity
  let ρ := 2 * A
  have hρ : 1 ≤ ρ := by
    have h := Real.sqrt_le_sqrt hΓ
    rw [Real.sqrt_one] at h
    dsimp [ρ, A]
    linarith
  obtain ⟨_, κP, δ, _, hκP, hδ, hSeed⟩ := routeB_selectedNativeMarkedUVSeed_of_properWords P ρ hρ
  refine ⟨δ, hδ, ?_⟩
  intro i g hg u w D c d amp labels V hz
  obtain ⟨_, hP, _, _⟩ := hSeed i g hg u
  let κ := min κP cap
  have hκ : 0 < κ := lt_min hκP hCap
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hP' : nativeJetPlaneFamilyMass (labels.degree 1) κ ρ 1 1 (labels.directions 1) (V 1) < ⊤ :=
    (nativeJetPlaneFamilyMass_mono_spatial _ (fun _ => ⟨.inr ⟨0, by decide⟩⟩) (min_le_left ..)
      ρ 1 1 _ _).trans_lt hP
  have hd : ‖d‖ ≤ 4 := (nativeDivisor_inv_norm_le_of_smallStepRatio D g 0 hz).trans (by norm_num)
  have hSize : nativeJetPlaneFamilyMass (labels.degree 1) κ A 1 1 (labels.directions 1)
      (fun l => d^(labels.degree 1 l/2) • V 1 l) < ⊤ := by
    refine (plane_degreeReserve labels 1 κ ρ 1 A hA.le d ?_ V).trans_lt hP'
    have h := Real.sqrt_le_sqrt hd
    rw [show Real.sqrt 4 = 2 by norm_num] at h
    exact (mul_le_mul_of_nonneg_left h hA.le).trans_eq (mul_comm _ _)
  have hWind (l : MarkedUVPositionIndex 1) :
      (∫⁻ y, referencePlanar_steinerWeight κ ((1 : ℝ) • y) ∂(V 1 l).variation) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right ((ENNReal.le_tsum l).trans_lt hP').ne
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hGram : Γ ≤ (A/4)^2 := by
    dsimp only [A]
    rw [show 8 * Real.sqrt Γ / 4 = 2 * Real.sqrt Γ by ring, mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  let cost : ℝ≥0∞ :=
    ENNReal.ofReal (2 * ‖nativeDivisor D g 1‖⁻¹ * (c / 2)⁻¹^2 * ‖amp‖⁻¹^2 / (A/2)^2) *
      ENNReal.ofReal (16*Γ/A^2)
  let mass (l : MarkedUVPositionIndex 1) :=
    nativeJetPlaneFamilyMass (m := 1) (fun _ : Unit => labels.degree 1 l) κ A 1 1
      (fun _ => labels.directions 1 l) (fun _ => d^(labels.degree 1 l/2) • V 1 l)
  have hMassSum : (∑' l, mass l) = nativeJetPlaneFamilyMass (labels.degree 1) κ A 1 1
      (labels.directions 1) (fun l => d^(labels.degree 1 l/2) • V 1 l) := by
    unfold mass nativeJetPlaneFamilyMass
    apply tsum_congr
    intro l
    rw [tsum_fintype, Fintype.sum_unique]
    rfl
  let probe (l : MarkedUVPositionIndex 1) (K : NativePositionProperUnarySubset (labels.colors 1 l)) :=
    routeBPlaneOutgoingProbe D g w 1 amp K.val.colors (K.val.directions (fun _ => labels.directions 1 l))
      (K.val.coefficient (nativePositionShellGeometryP D g 0) 0 (fun _ => labels.directions 1 l)
        (fun k => ⟨0,k⟩) (fun _ => V 1 l) (fun _ => d) 1)
  have hL (l : MarkedUVPositionIndex 1) : (∑' K, ‖probe l K‖ₑ) ≤ cost * mass l := by
    let : IsFiniteMeasure (V 1 l).variation := complexMeasure_isFiniteMeasure_variation _
    have hWind' : (∫⁻ y : (Fin (labels.degree 1 l) ⊕ Fin (1 : ℕ)) → ℝ × ℝ,
        referencePlanar_steinerWeight κ ((1 : ℝ) • y) ∂(V 1 l).variation) < ⊤ := hWind l
    have H := hBudget i g 0 (hz.trans (by norm_num)) κ hκ.le (min_le_right κP cap)
      (labels.even 1 l) (labels.colors 1 l) (labels.directions 1 l)
      (fun _ => Nat.zero_le _) (V 1 l) d (A/2) A (half_pos hA) hA (by linarith) hGram
      (by simpa only [pow_zero, inv_one] using hWind') w amp
    simpa only [D, c, probe, cost, mass, Nat.zero_add, pow_zero, inv_one] using H
  have hRow (l : MarkedUVPositionIndex 1) : ‖∑' K, ‖probe l K‖‖ₑ ≤ cost * mass l := by
    rw [Real.enorm_eq_ofReal (tsum_nonneg (fun _ => norm_nonneg _)),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) Summable.of_finite]
    simpa only [ofReal_norm] using hL l
  change Summable (fun l => ∑' K, ‖probe l K‖)
  apply Summable.of_enorm
  refine ((ENNReal.tsum_le_tsum hRow).trans_lt ?_).ne
  rw [ENNReal.tsum_mul_left, hMassSum]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hSize

/-- The signed proper unary limit for the two chiral components of the
selected UV seed is the lattice Wick fibre of its matched marginal. -/
theorem routeB_selectedNativeUVSelf_tendsto_canonical_of_matchedMarginal
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ ball (0 : ℂ) δ → ∀ (t : Fin 2) (a : Bool → ℂ),
      let D := packet7C3SelectedChart P i
      let d := (nativeDivisor D g 0)⁻¹
      let G := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true 0)
      let α : Fin 2 → Fin 4 := ![jetBlackLabel t, jetWhiteLabel t]
      let w := packet7C3Chirality (referenceLatticeOrientedFlavor D t)
      let u (χ : Bool) : ℤˣ := if χ then 1 else -1
      let I := Bool × MarkedUVPositionIndex 1
      let deg (l : I) := (markedUVPositionLabels D (u l.1)).degree 1 l.2
      let col (l : I) := (markedUVPositionLabels D (u l.1)).colors 1 l.2
      let dirs (l : I) := (markedUVPositionLabels D (u l.1)).directions 1 l.2
      let U (l : I) := markedUVPositionSeed D g (u l.1) 1 l.2
      let V (l : I) := (a l.1 * d^(deg l/2)) • (U l).map (fermionRestrict (deg l) 1)
      let S (χ : Bool) := gmt20NativeSourcePotential (packet7C3Parameters D)
        packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g (u χ) (u χ) 0
      ‖nativeStepRatio D g 0‖ ≤ 1/201 → nativeDivisor D g 1 ≠ 0 →
      ∀ {κ ρ σ c₁ cΓ : ℝ} (_Gctrl : JetKernelTreeShellControl G κ σ c₁ cΓ)
        (J B : JetKernel D.shell.p),
        0 < κ → 0 < ρ → J.FiniteAt κ ρ σ →
        J.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) → J.ReferenceFlavorNeutral →
        PlaneLeafSymbolInv D deg col dirs V 0 (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) J →
        PlaneLabelSizeData D deg dirs V (2 * infraredScale D.shell 0) →
        (∀ l, PlaneFlavourNeutral D (col l) ∨ V l = 0) →
        PlaneHintAtDep P i 0 (fun _ : Fin 1 => deg) (fun _ => col) (fun _ => dirs) (fun _ => V) g 0 0 1 →
        (∀ l (K : NativePositionProperUnarySubset (col l)),
          PlaneHistoryMass D g 0 K.val 0 (fun _ => dirs l) (fun _ => U l) 1) →
        Tendsto (fun L => -(nativeDivisor D g 1 * ∑ χ,
          a χ * nativeOutgoingProbe D g w L 1 (nativeSelfContraction D g L 0 (S χ L)))) atTop
          (𝓝 (wickFibreValue G (markedKernel J B) α 0 0)) := by
  classical
  obtain ⟨δm, hδm, hMass⟩ := routeB_selectedNativeUVUnaryProbes_summable_on_matchedSeed P
  obtain ⟨δs, hδs, hSelf⟩ := routeB_selectedNativeUVSelf_tendsto_on_matchedSeed P
  refine ⟨min δm δs, lt_min hδm hδs, ?_⟩
  intro i g hg t a D d G α w u I deg col dirs U V S hz hdiv κ ρ σ c₁ cΓ
    Gctrl J B hκ hρ hJ hSupp hNeu hInv hSize hFlavor hHint hHist
  have hgM := ball_subset_ball (min_le_left δm δs) hg
  have hgS := ball_subset_ball (min_le_right δm δs) hg
  let c := packet7InitialRadius D
  let amp : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let probe (l : I) (K : NativePositionProperUnarySubset (col l)) :=
    routeBPlaneOutgoingProbe D g w 1 amp K.val.colors (K.val.directions (fun _ => dirs l))
      (K.val.coefficient (nativePositionShellGeometryP D g 0) 0 (fun _ => dirs l)
        (fun k => ⟨0,k⟩) (fun _ => U l) (fun _ => d) 1)
  have hAbs : Summable (fun l : Bool × MarkedUVPositionIndex 1 => ∑' K, ‖a l.1 * probe l K‖) := by
    apply (summable_prod_of_nonneg (fun _ => tsum_nonneg (fun _ => norm_nonneg _))).mpr
    refine ⟨fun χ => ?_, Summable.of_finite⟩
    have hχ : Summable (fun l => ∑' K, ‖probe (χ,l) K‖) := hMass i g hgM (u χ) w hz
    simpa only [norm_mul, tsum_mul_left] using hχ.mul_left ‖a χ‖
  have hDeg (l : I) : 2 ≤ deg l := by
    rcases l with ⟨χ, _ | k⟩
    · exact le_rfl
    · exact k.1.property.1
  have hEven (l : I) : Even (deg l) := (markedUVPositionLabels D (u l.1)).even 1 l.2
  have hSigned := routeB_wickFibreValue_unary_hasSum_signedProbes_of_matchedRows P i g 0 t
    deg col dirs U (fun l => a l.1) (hz.trans (by norm_num)) hdiv Gctrl J B
    hκ hρ hJ hSupp hNeu hDeg hEven hInv hSize hFlavor hHint hHist hAbs
  have hRead : (∑' l : I, -(nativeDivisor D g 1 * (a l.1 * ∑' K, probe l K))) =
      wickFibreValue G (markedKernel J B) α 0 0 := hSigned.tsum_eq
  rw [hSigned.summable.tsum_prod] at hRead
  simp only [tsum_neg, tsum_mul_left, tsum_fintype (f := fun _ : Bool => _)] at hRead
  have hTarget : -(nativeDivisor D g 1 * ∑ χ : Bool, a χ * (∑' l, ∑' K, probe (χ,l) K)) =
      wickFibreValue G (markedKernel J B) α 0 0 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact hRead
  rw [← hTarget]
  apply Tendsto.neg
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro χ _
  have hχ : Tendsto (fun L => nativeOutgoingProbe D g w L 1
      (nativeSelfContraction D g L 0 (S χ L))) atTop
        (𝓝 (∑' l, ∑' K, probe (χ,l) K)) := hSelf i g hgS (u χ) w hz
  exact hχ.const_mul (a χ)

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The zero ordinary order of the actual restored singleton is the
incoming carry plus the signed native unary limit on its matched marginal. -/
theorem routeBRestoredInitialOrdinaryQuartic_zeroOrder_tendsto_of_matchedMarginal
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ),
      (g : ℂ) ∈ ball (0 : ℂ) δ → ∀ (bWide : ℝ) (c : Fin 3 → Fin 2 → ℂ)
        (F : RouteBReferenceOrders) (hfin) (e : Fin 3) (t : Fin 2),
      let A := movingNativeChart (P.O i.1 i.2)
      let D := packet7C3SelectedChart P i
      let X := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive
      let u (χ : Bool) : ℤˣ := if χ then 1 else -1
      let a (χ : Bool) := -c e (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) /
        packet9InitialDensity D g (u χ)
      let d := (nativeDivisor D g 0)⁻¹
      let I := Bool × MarkedUVPositionIndex 1
      let deg (l : I) := (markedUVPositionLabels D (u l.1)).degree 1 l.2
      let col (l : I) := (markedUVPositionLabels D (u l.1)).colors 1 l.2
      let dirs (l : I) := (markedUVPositionLabels D (u l.1)).directions 1 l.2
      let U (l : I) := markedUVPositionSeed D g (u l.1) 1 l.2
      let V (l : I) := (a l.1 * d^(deg l / 2)) • (U l).map (fermionRestrict (deg l) 1)
      let w := packet7C3Chirality (referenceLatticeOrientedFlavor D t)
      let S (χ : Bool) := gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g (u χ) (u χ) 0
      ‖nativeStepRatio D g 0‖ ≤ 1/201 → nativeDivisor D g 1 ≠ 0 →
      (1 + routeBReferenceIncoming D g 0 ≠ 0) →
      PhysicalT2SourceCovariant (physicalKernelChart A false).p (X.sourcePrepared 0) →
      SourceLaw (fun l => X.sourcePrepared 0 [l.1]) →
      ∀ {κ ρ σ c₁ cΓ : ℝ} (_Gctrl : JetKernelTreeShellControl (X.paired 0) κ σ c₁ cΓ)
        (J B : JetKernel (physicalKernelChart A false).p),
        0 < κ → 0 < ρ → σ ≤ 1 → Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
        X.sourcePrepared 0 [] = B.value → B.FiniteAt κ ρ σ → (c₁ / cΓ) * (B.normAt κ ρ σ).toReal ≤ 1 / 2 →
        Summable (fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖X.sourcePrepared 0 [(0,e)] z.1 z.2.1 z.2.2‖) →
        J.FiniteAt κ ρ σ → J.ReferenceFlavorNeutral → J.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) →
        (∀ n α x, HasSum (fun y : Pt => X.sourcePrepared 0 [(selectedPatchFourierCoord y,e)] n α x)
          (J.value n α x)) →
        PlaneLeafSymbolInv D deg col dirs V 0 (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) J →
        PlaneLabelSizeData D deg dirs V (2 * infraredScale D.shell 0) →
        (∀ l, PlaneFlavourNeutral D (col l) ∨ V l = 0) →
        PlaneHintAtDep P i 0 (fun _ : Fin 1 => deg) (fun _ => col) (fun _ => dirs) (fun _ => V) g 0 0 1 →
        (∀ l (K : NativePositionProperUnarySubset (col l)),
          PlaneHistoryMass D g 0 K.val 0 (fun _ => dirs l) (fun _ => U l) 1) →
        Tendsto (fun L => X.sourceCarry 0 (0,e) t t - nativeDivisor D g 1 * ∑ χ,
          a χ * nativeOutgoingProbe D g w L 1 (nativeSelfContraction D g L 0 (S χ L))) atTop
          (𝓝 (X.diagonalOrdinaryOrder 0 (0,e) t 0)) := by
  classical
  obtain ⟨δ, hδ, hSelf⟩ := routeB_selectedNativeUVSelf_tendsto_canonical_of_matchedMarginal P
  refine ⟨δ, hδ, ?_⟩
  intro i g hg bWide c F hfin e t A D X u a d I deg col dirs U V w S hz hdiv hRatio
    hCov hLaw κ ρ σ c₁ cΓ Gctrl J B hκ hρ hσ hReserve hOrd hB hSmall hDisc
    hJ hNeu hSupp hRead hInv hSize hFlavor hHint hHist
  obtain ⟨J', _, hRead', hOrders⟩ :=
    X.diagonalOrdinaryOrders_hasSum_canonical_of_discMass 0 e hCov hLaw Gctrl
      hσ hρ hReserve B hOrd hB hSmall hDisc rfl
  have hJJ : J' = J := JetKernel.ext_value _ _ (by
    funext n α x
    exact (hRead' n α x).unique (hRead n α x))
  let G := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true 0)
  have hPair : X.paired 0 = G := by
    change (routeBOrientedTaylorRun A bWide g c F hfin).toPrimitive.paired 0 = G
    exact (routeBOrientedTaylorRun_paired_eq_nativeShell A bWide g c F hfin 0 hRatio).1
  have hCtrl : JetKernelTreeShellControl G κ σ c₁ cΓ := hPair ▸ Gctrl
  have hLimit := hSelf i g hg t a hz hdiv hCtrl J B hκ hρ hJ hSupp hNeu hInv hSize hFlavor hHint hHist
  have hZero := (hOrders t).2.1
  rw [hJJ, hPair] at hZero
  rw [hZero]
  refine (hLimit.const_add (X.sourceCarry 0 (0,e) t t)).congr ?_
  intro L
  simp only [sub_eq_add_neg, D, w, S, u]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
