-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingCompactScaledPlateau
public import TiltedIsing.Impl.RG.FirstIntegrationFastDecayNode
import all TiltedIsing.Impl.Transfer.WitnessMovingCompactCutoffJets
import all TiltedIsing.Impl.Transfer.WitnessMovingCompactFastMass
import TiltedIsing.Impl.RG.DressedDispersionFamilyFastSymbolJets
import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import Mathlib.Tactic

/-! # Scale dependence of the actual fast-row exponent -/

public section

namespace TiltedIsing.Impl.Transfer

open Filter RG Lozenge
open scoped BigOperators ContDiff Topology

private theorem witnessMovingCutoff_gevrey_scaled {ι : Type*} (family : ι → DressedDispersionSourceFastFamily)
    (s A B R : ℝ) (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) (hR : 0 < R)
    (hscale : ∀ i, s ≤ (family i).s₀.val)
    (hmatrix : ∀ i, (dressedSourceChartControl (family i).source).matrixBound ≤ R)
    (χ : ℝ × ℝ → ℝ) (hχ : IsGevreyTwo χ)
    (hjet : ∀ n q, ‖iteratedFDeriv ℝ n (fun q => (χ q : ℂ)) q‖ ≤
      A * B ^ n * (Nat.factorial n : ℝ)^2)
    (hprofile : ∀ i, (family i).source.chart.chi = χ) :
    let I := Σ i : ι, DressedSourceParameter (family i).s₀.val (family i).bStar
    let f (iz : I) k := (physicalDispersionCutoff (sourceFastSetup (family iz.1) iz.2) k : ℂ)
    (∀ iz, ContDiff ℝ ∞ (f iz)) ∧
      ∀ iz n k, ‖iteratedFDeriv ℝ n (f iz) k‖ ≤
        (2 * A) * (B * (2 * R) / s) ^ n * (Nat.factorial n : ℝ)^2 := by
  let I := Σ i : ι, DressedSourceParameter (family i).toSmall.s₀.1 (family i).toSmall.bStar
  let P (iz : I) := sourceFastSetup (family iz.1) iz.2
  let L (iz : I) := ((family iz.1).s₀.1⁻¹ : ℝ) • dressedChartMatrixApplyCLM
    (dressedDispersionFamilyCoordinateMatrix (family iz.1).source.chart (family iz.1).s₀ iz.2.val)
  have hle (i : ι) :
      let C := dressedSourceChartControl (family i).source
      (family i).s₀.1 ≤ C.scaleBound ∧ (family i).bStar ≤ C.scaleBound := by
    let F := family i
    let C := dressedSourceChartControl F.source
    have hα := dressedSourceFastScale_spec F.source
    have hS := dressedDispersionSourceSmallScale_spec F.source
    have hE := dressedSourceContinuityEpsilon_spec F.source
    have h := hα.2.1.trans (hS.2.1.trans hE.2.1)
    exact ⟨F.s₀_small.trans h, F.bStar_small.trans h⟩
  have hL (iz : I) : ‖L iz‖ ≤ 2 * R / s := by
    let F := family iz.1
    let C := dressedSourceChartControl F.source
    obtain ⟨hsC,hbC⟩ := hle iz.1
    have hentry := C.coordinateEntriesBound F.s₀.1 F.s₀.property hsC
      F.bStar F.bStar_pos hbC iz.2.val iz.2.property
    have hmatrixNorm := dressedChartMatrixApplyCLM_opNorm_le _ _ C.matrixBound_pos.le hentry
    dsimp only [L]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr F.s₀.property.le)]
    rw [mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
        (hmatrixNorm.trans (mul_le_mul_of_nonneg_left (hmatrix iz.1) (by norm_num)))
        F.s₀.property.le |>.trans (div_le_div_of_nonneg_left (by positivity) hs (hscale iz.1))
  have hBL : 0 < B * (2 * R) / s := by positivity
  have hsm (iz : I) : ContDiff ℝ ∞ (fun q => (χ (L iz q) : ℂ)) :=
    (isGevreyTwo_ofReal hχ).1.comp_continuousLinearMap
  have hjets (iz : I) (n : ℕ) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ n (fun q => (χ (L iz q) : ℂ)) q‖ ≤
        A * (B * (2 * R) / s) ^ n * (Nat.factorial n : ℝ)^2 := by
    have hc : ContDiff ℝ (n : ℕ∞ω) (fun q => (χ q : ℂ)) := (isGevreyTwo_ofReal hχ).1.of_le (by simp)
    calc
      _ ≤ ‖iteratedFDeriv ℝ n (fun q => (χ q : ℂ)) (L iz q)‖ * ‖L iz‖ ^ n := by
        change ‖iteratedFDeriv ℝ n ((fun q => (χ q : ℂ)) ∘ L iz) q‖ ≤ _
        rw [(L iz).iteratedFDeriv_comp_right hc q le_rfl]
        simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ n (fun q => (χ q : ℂ)) (L iz q)) (fun _ => L iz)
      _ ≤ (A * B ^ n * (Nat.factorial n : ℝ)^2) * (2 * R / s) ^ n :=
        mul_le_mul (hjet n (L iz q)) (pow_le_pow_left₀ (norm_nonneg _) (hL iz) _)
          (by positivity) (by positivity)
      _ = _ := by rw [mul_div_assoc, mul_pow]; ring
  have hlocal (iz : I) :
      (fun q => (physicalDispersionAdaptedCutoff (P iz) q : ℂ)) = fun q => (χ (L iz q) : ℂ) := by
    funext q
    let F := family iz.1
    change (physicalDispersionAdaptedCutoff
      (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily (F.toSmall.sourceParameter iz.2))
        q : ℂ) = _
    rw [dressedDispersionSourceFamilySetup_cutoff_eq]
    congr 1
    change F.source.chart.chi _ = χ _
    rw [show F.source.chart.chi = χ from hprofile iz.1]
    congr 1
    simp only [L, smul_apply, dressedChartMatrixApplyCLM_apply]
    ext <;> simp [div_eq_mul_inv, smul_eq_mul, mul_comm, F,
      DressedDispersionSourceFastFamily.toSmall, DressedDispersionSourceFamilySmall.toSourceFamily,
      DressedDispersionSourceFamilySmall.sourceParameter]
  refine ⟨?_, ?_⟩
  · intro iz
    obtain ⟨_,_,_,_,hsmooth,_⟩ := (family iz.1).physicalCutoff_uniformGevreyTwo
    exact hsmooth iz.2
  · intro iz n k
    let F := family iz.1
    let C := dressedSourceChartControl F.source
    let support := C.matrixBound * F.s₀.1
    have hSupport : 0 ≤ support := mul_nonneg C.matrixBound_pos.le F.s₀.property.le
    have hSupportπ : support < Real.pi := by
      have he := F.s₀_small.trans ((dressedSourceFastScale_spec F.source).2.1.trans
        ((dressedDispersionSourceSmallScale_spec F.source).2.1.trans
          (dressedSourceContinuityEpsilon_support_scale F.source)))
      have hden : 0 < C.matrixBound + 1 := by have := C.matrixBound_pos; linarith
      have he' := (le_div_iff₀ hden).mp he
      dsimp [support]
      nlinarith [F.s₀.property]
    let f := fun q => (physicalDispersionAdaptedCutoff (P iz) q : ℂ)
    have hzero (q : ℝ × ℝ) (hq : support < momentumNorm q) : f q = 0 := by
      by_contra hf
      have hnon : dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ iz.2.val q ≠ 0 := by
        have heq := dressedDispersionSourceFamilySetup_cutoff_eq F.toSmall.toSourceFamily
          (F.toSmall.sourceParameter iz.2) q
        change physicalDispersionAdaptedCutoff (P iz) q =
          dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ iz.2.val q at heq
        rw [← heq]
        intro hz
        apply hf
        change (physicalDispersionAdaptedCutoff (P iz) q : ℂ) = 0
        exact_mod_cast hz
      exact (not_lt_of_ge (C.plusSupport F.s₀.1 F.s₀.property (hle iz.1).1
        F.bStar F.bStar_pos (hle iz.1).2 iz.2.val iz.2.property q hnon)) hq
    let fPlus := fun q => f (physicalTorusChartDifference q (physicalDispersionPlusCenter (P iz)))
    let fMinus := fun q => f (physicalTorusChartDifference q (physicalDispersionMinusCenter (P iz)))
    have hfSmooth : ContDiff ℝ ∞ f := by
      rw [show f = _ from hlocal iz]
      exact hsm iz
    have hfJet (n : ℕ) (q : ℝ × ℝ) :
        ‖iteratedFDeriv ℝ n f q‖ ≤ A * (B * (2 * R) / s) ^ n * (Nat.factorial n : ℝ)^2 := by
      rw [show f = _ from hlocal iz]
      exact hjets iz n q
    have hf : IsGevreyTwo f := ⟨hfSmooth, A, _, hA, hBL, hfJet⟩
    have hplus := isGevreyTwo_comp_physicalTorusChartDifference hf support hSupport hSupportπ hzero
      (physicalDispersionPlusCenter (P iz))
    have hminus := isGevreyTwo_comp_physicalTorusChartDifference hf support hSupport hSupportπ hzero
      (physicalDispersionMinusCenter (P iz))
    have hj (p : ℝ × ℝ) := movingCutoff_periodicJet_le p A _ support hA hBL
      hSupport hSupportπ hzero hfJet n k
    have hadd : (fun q => (physicalDispersionCutoff (P iz) q : ℂ)) = fPlus + fMinus := by
      funext q
      simp [fPlus, fMinus, f, physicalDispersionCutoff, physicalDispersionPlusCenter,
        physicalDispersionMinusCenter]
    change ‖iteratedFDeriv ℝ n (fun q => (physicalDispersionCutoff (P iz) q : ℂ)) k‖ ≤ _
    rw [hadd]
    rw [iteratedFDeriv_add (hplus.1.of_le (by simp)) (hminus.1.of_le (by simp))]
    exact (norm_add_le _ _).trans
      ((add_le_add (hj _) (hj _)).trans_eq (by ring))

private theorem movingFast_numerator_jets_at {ι : Type*} {χ : ι → ℝ × ℝ → ℂ}
    (A B : ℝ) (_hA : 0 < A) (hB : 0 < B)
    (hs : ∀ i, ContDiff ℝ ∞ (χ i))
    (hj : ∀ i n k, ‖iteratedFDeriv ℝ n (χ i) k‖ ≤ A * B ^ n * (Nat.factorial n : ℝ)^2) :
    (∀ i, ContDiff ℝ ∞ (fun k => 1 - χ i k)) ∧
      ∀ i k a b, ‖shellMultiPartial (fun q => 1 - χ i q) (a,b) k‖ ≤
        (1 + A) * B ^ (a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
  refine ⟨fun i => contDiff_const.sub (hs i), ?_⟩
  intro i k a b
  let g := fun q => (1 : ℂ) - χ i q
  have hg : ContDiff ℝ ∞ g := contDiff_const.sub (hs i)
  refine (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
    hg.contDiffOn k (Set.mem_univ k) a b).trans ?_
  generalize a+b = n
  cases n with
  | zero =>
    have hχ₀ := hj i 0 k
    simp only [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, one_pow,
      mul_one] at hχ₀ ⊢
    exact (norm_sub_le _ _).trans (by simpa using add_le_add_left hχ₀ 1)
  | succ n =>
    have hcs : ContDiff ℝ (↑(n+1 : ℕ) : ℕ∞ω) (χ i) := (hs i).of_le (by simp)
    change ‖iteratedFDeriv ℝ (n+1) ((fun _ : ℝ × ℝ => (1 : ℂ)) - χ i) k‖ ≤ _
    have hone : ContDiffAt ℝ (↑(n+1 : ℕ) : ℕ∞ω) (fun _ : ℝ × ℝ => (1 : ℂ)) k :=
      contDiff_const.contDiffAt
    rw [iteratedFDeriv_sub_apply (i := n + 1) hone hcs.contDiffAt]
    simp only [iteratedFDeriv_succ_const, Pi.zero_apply, zero_sub, norm_neg]
    exact (hj i (n+1) k).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hB.le _)) (sq_nonneg _))

private theorem movingFast_coordinateJets_at {ι : Type*}
    (family : ι → DressedDispersionSourceFastFamily)
    (N R δ : ℝ) (hN : 0 < N) (hR : 0 < R) (hδ : 0 < δ)
    (hbare : ∀ i z n k,
      ‖iteratedFDeriv ℝ n (sourceFastSetup (family i) z).mu k‖ ≤
        N * R ^ n * (Nat.factorial n : ℝ)^2)
    (A S : ℝ) (hA : 0 < A) (hS : 0 < S)
    (hs : ∀ (iz : Σ i : ι, DressedSourceParameter (family i).s₀.val (family i).bStar),
      ContDiff ℝ ∞ (fun k => (physicalDispersionCutoff (sourceFastSetup (family iz.1) iz.2) k : ℂ)))
    (hj : ∀ (iz : Σ i : ι, DressedSourceParameter (family i).s₀.val (family i).bStar) n k,
      ‖iteratedFDeriv ℝ n
        (fun q => (physicalDispersionCutoff (sourceFastSetup (family iz.1) iz.2) q : ℂ)) k‖ ≤
        A * S ^ n * (Nat.factorial n : ℝ)^2)
    (hplateau : ∀ i z k, ‖(sourceFastSetup (family i) z).mu k‖ < δ →
      physicalDispersionCutoff (sourceFastSetup (family i) z) k = 1) :
    let C := 1 + A
    let M := max S (4 * R * (1 + δ⁻¹ * N))
    (∀ i z, ContDiff ℝ ∞ (movingFastCovarianceSymbol (sourceFastSetup (family i) z))) ∧
    ∀ i z k a b,
      ‖shellMultiPartial (movingFastCovarianceSymbol (sourceFastSetup (family i) z)) (a,b) k‖ ≤
        (C * δ⁻¹) * (2 * M) ^ (a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
  intro C M
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨hs, hj⟩ := movingFast_numerator_jets_at A S hA hS hs hj
  have hM : 0 < M := hS.trans_le (le_max_left _ _)
  have hlocal (i : ι) (z : DressedSourceParameter (family i).toSmall.s₀.1
      (family i).toSmall.bStar) (k : ℝ × ℝ) :
      ContDiffAt ℝ ∞ (movingFastCovarianceSymbol (sourceFastSetup (family i) z)) k ∧
      ∀ a b,
        ‖shellMultiPartial (movingFastCovarianceSymbol (sourceFastSetup (family i) z)) (a,b) k‖ ≤
          (C * δ⁻¹) * (2 * M) ^ (a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
    let P := sourceFastSetup (family i) z
    let f := movingFastCovarianceSymbol P
    let g : ℝ × ℝ → ℂ := fun q => 1 - (physicalDispersionCutoff P q : ℂ)
    have hμ : ContDiff ℝ ∞ P.mu := (family i).source.bareMomentumGevreyTwo.1
    have hg : ContDiff ℝ ∞ g := hs ⟨i,z⟩
    have hf : f = fun q => g q * (P.mu q)⁻¹ := by
      funext q
      by_cases hq : P.mu q = 0
      · simp [f, movingFastCovarianceSymbol, hq]
      · simp [f, movingFastCovarianceSymbol, hq, g, div_eq_mul_inv]
    by_cases hk : ‖P.mu k‖ < δ
    · have hzero : f =ᶠ[𝓝 k] (fun _ => (0 : ℂ)) := by
        filter_upwards [(isOpen_lt hμ.continuous.norm continuous_const).mem_nhds hk] with q hq
        rw [hf]
        have hq' : physicalDispersionCutoff P q = 1 := hplateau i z q hq
        simp [g, hq']
      refine ⟨contDiff_const.contDiffAt.congr_of_eventuallyEq hzero, fun a b => ?_⟩
      change ‖shellMultiPartial f (a,b) k‖ ≤ _
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1,0) a
        (infraredDirectionalJet_congr (0,1) b hzero)).eq_of_nhds]
      have hz (v : ℝ × ℝ) (n : ℕ) :
          infraredDirectionalJet v n (fun _ => (0 : ℂ)) = fun _ => 0 := by
        cases n <;> simp [infraredDirectionalJet, infraredDirectionalJet_const]
      rw [hz, hz, norm_zero]
      positivity
    · have hlo : δ ≤ ‖P.mu k‖ := le_of_not_gt hk
      have hk' : P.mu k ≠ 0 := by
        intro hz
        rw [hz, norm_zero] at hlo
        exact (not_le_of_gt hδ) hlo
      let U := {q | P.mu q ≠ 0}
      have hU : IsOpen U := isOpen_ne_fun hμ.continuous continuous_const
      have hmem : k ∈ U := hk'
      have hinv : ContDiffOn ℝ ∞ (fun q => (P.mu q)⁻¹) U :=
        hμ.contDiffOn.inv (fun _ hq => hq)
      refine ⟨?_, fun a b => ?_⟩
      · change ContDiffAt ℝ ∞ f k
        rw [hf]
        exact (hg.contDiffOn.mul hinv).contDiffAt (hU.mem_nhds hmem)
      · change ‖shellMultiPartial f (a,b) k‖ ≤ _
        rw [hf]
        apply shellMultiPartial_mul_gevreyTwo_bound hU hg.contDiffOn hinv k hmem
          C δ⁻¹ M hC.le (by positivity) hM.le
        · intro a b
          exact (hj ⟨i,z⟩ k a b).trans (by gcongr; exact le_max_left _ _)
        · intro a b
          have hrec := shellMultiPartial_inverse_gevreyTwo hU
            hμ.contDiffOn (fun _ hq => hq) k hmem δ N R hδ hN hR hlo
            (fun a b => (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hμ.contDiffOn
              k (Set.mem_univ k) a b).trans (hbare i z (a+b) k)) a b
          exact hrec.trans (by gcongr; exact le_max_right _ _)
  exact ⟨fun i z => contDiff_iff_contDiffAt.mpr fun k => (hlocal i z k).1,
    fun i z k => (hlocal i z k).2⟩

/-- On compact liquid weights, the actual fast row admits a spatial
exponent proportional to `√s` with the coefficient chosen before the
scale and chart family. The summable mass may depend on the fixed scale.
The bare-zero plateau and the cutoff derivative bounds both use the
same chart matrix bound (Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem witnessMovingFastEnvelope_uniform_scaled {ι : Type*}
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (weight : ι → K)
    (A N R : ℝ) (hA : 0 < A) (hN : 0 < N) (hR : 0 < R)
    (hbare : ∀ (w : K) n k,
      ‖iteratedFDeriv ℝ n (kasteleynSymbol w.val.toLiquidHoneycombWeights) k‖ ≤
        N * R ^ n * (Nat.factorial n : ℝ)^2) :
    ∃ η > 0, ∀ (family : ι → DressedDispersionSourceFastFamily) (s : ℝ),
      0 < s → s ≤ 1 → (∀ i, s ≤ (family i).s₀.val) →
      (∀ i, (dressedSourceChartControl (family i).source).matrixBound ≤ A) →
      (∀ i, (family i).source.chart = kasteleynFamilyChart (weight i).val.toLiquidHoneycombWeights) →
      ∃ (Cfast M : ℝ) (row : HexCoord → ℝ), 0 < Cfast ∧ 0 < M ∧
        (∀ x, 0 ≤ row x) ∧
        Summable (fun x => firstIntegrationTreeSpatialWeight (η * Real.sqrt s) x * row x) ∧
        (∑' x, firstIntegrationTreeSpatialWeight (η * Real.sqrt s) x * row x) ≤ M ∧
        ∀ i z,
          (∀ k, ‖movingFastCovarianceSymbol (sourceFastSetup (family i) z) k‖ ≤ Cfast) ∧
          (∀ x, ‖dressedSourceFastSpatialMatrixElement (family i) z x‖ ≤ row x) ∧
          ∀ (J : Finset (Fin 3)) (u : Fin 3 → ℂ), (∀ r ∈ J, ‖u r‖ ≤ 1) →
            ∀ x, ‖∑ r ∈ J, u r * dressedSourceFastSpatialMatrixElement (family i) z
              (fatPatternSymbolNeighbor x r)‖ ≤ row x := by
  obtain ⟨δ, hδ, hplateau⟩ := witnessMoving_symbolSublevel_uniform_scaled K hK weight A hA
  have hχ := honeycombShellCutoff_gevreyTwo
  obtain ⟨_, C, B, hC, hB, jets⟩ := isGevreyTwo_ofReal hχ
  let D := (1 + 2 * C) / δ
  let L := 2 * max (B * (2 * A)) (4 * R * (1 + N / δ))
  let η := ((Real.log 4 / 4) / Real.sqrt (Real.sqrt 2 * L)) / 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, ?_⟩
  intro family s hs hs₁ hscale hmatrix hchart
  have hμ (i : ι) (z : DressedSourceParameter (family i).s₀.val (family i).bStar) :
      (sourceFastSetup (family i) z).mu = kasteleynSymbol (weight i).val.toLiquidHoneycombWeights := by
    funext k
    change (family i).source.chart.D.μ (physicalPlaneToComplex k) = _
    simpa only [hchart i, kasteleynFamilyChart] using
      kasteleynBareDispersion_plane (weight i).val.toLiquidHoneycombWeights k
  have hp (i : ι) : Complex.equivRealProd ((family i).source.chart.p 0) =
      liquidRootPlus (weight i).val.toLiquidHoneycombWeights := by
    simp [hchart i, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex,
      Complex.equivRealProd]
  have hm (i : ι) : Complex.equivRealProd ((family i).source.chart.p 1) =
      liquidRootMinus (weight i).val.toLiquidHoneycombWeights := by
    simp [hchart i, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex,
      Complex.equivRealProd]
  obtain ⟨hsm, hj⟩ := witnessMovingCutoff_gevrey_scaled family s C B A hs hC hB hA hscale
    hmatrix honeycombShellCutoff hχ jets (fun i => by simp [hchart i, kasteleynFamilyChart])
  obtain ⟨hfastSmooth, hfastJet⟩ := movingFast_coordinateJets_at family N R (δ * s) hN hR
    (mul_pos hδ hs) (fun i z n k => by rw [hμ i z]; exact hbare (weight i) n k)
    (2 * C) (B * (2 * A) / s) (by positivity) (by positivity) hsm hj
    (hplateau family s hs hs₁ hscale hmatrix hμ hp hm)
  have hAmp : (1 + 2 * C) * (δ * s)⁻¹ = D / s := by unfold D; field_simp
  have hone : (1 : ℝ) ≤ 1 / s := (le_div_iff₀ hs).mpr (by simpa only [one_mul] using hs₁)
  have hRec : 4 * R * (1 + (δ * s)⁻¹ * N) ≤ 4 * R * (1 + N / δ) / s := calc
    _ = 4 * R * (1 + (N / δ) / s) := by
      rw [show (δ * s)⁻¹ * N = (N / δ) / s by field_simp]
    _ ≤ 4 * R * (1 / s + (N / δ) / s) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hone le_rfl) (by positivity)
    _ = _ := by rw [← add_div, mul_div_assoc]
  have hJetRate : 2 * max (B * (2 * A) / s) (4 * R * (1 + (δ * s)⁻¹ * N)) ≤ L / s := by
    rw [show L / s = 2 * (max (B * (2 * A)) (4 * R * (1 + N / δ)) / s) by
      unfold L
      rw [mul_div_assoc]]
    rw [← max_div_div_right hs.le]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl hRec) (by norm_num)
  let c := 2 * (η * Real.sqrt s)
  have hc : 0 < c := by dsimp [c]; positivity
  have hRate : (Real.log 4 / 4) / Real.sqrt (Real.sqrt 2 * (L / s)) = c := by
    rw [← mul_div_assoc, Real.sqrt_div (by positivity)]
    dsimp [c, η]
    field_simp
  have hdecay (i : ι) (z : DressedSourceParameter (family i).s₀.val (family i).bStar)
      (x : HexCoord) : ‖dressedSourceFastSpatialMatrixElement (family i) z x‖ ≤
        4 * (D / s) * Real.exp (-c * Real.sqrt (momentumNorm (x.1, x.2))) := by
    let P := sourceFastSetup (family i) z
    let f := movingFastCovarianceSymbol P
    have hperiod (k : ℝ × ℝ) (a b : ℤ) : f (k + (2 * Real.pi * a, 2 * Real.pi * b)) = f k := by
      unfold f movingFastCovarianceSymbol
      rw [P.mu_periodic, physicalDispersionCutoff_periodic]
    rw [← hRate]
    apply movingFast_decay_of_coordinateMoments (div_pos hD hs) (div_pos hL hs) x
    intro n
    rw [firstStepFamilyMoving_normalizedInverse (family i) z x]
    apply movingFast_coordinateMoments f (hfastSmooth i z) hperiod
    intro k _ a b
    refine (hfastJet i z k a b).trans ?_
    rw [hAmp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hJetRate _) (by positivity)) (sq_nonneg _)
  let a := η * Real.sqrt s
  let majorant (x : HexCoord) : ℂ :=
    (4 * (D / s) * Real.exp (-c * Real.sqrt (momentumNorm (x.1, x.2))) : ℝ)
  have hnorm (x : HexCoord) : ‖majorant x‖ =
      4 * (D / s) * Real.exp (-c * Real.sqrt (momentumNorm (x.1, x.2))) := by
    dsimp only [majorant]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨_, _, hmass⟩ := firstIntegrationExternalWeightedL1_le_of_decay c hc
  have hsum : Summable (fun x => firstIntegrationSpatialWeight a x * ‖majorant x‖) :=
    (hmass 1 (4 * (D / s)) a 0 one_pos le_rfl (by positivity)
      (by simp [a, c]) majorant (fun x => by simp [hnorm])).1
  let o : Fin 3 → HexCoord := ![(0, 0), (1, 0), (0, 1)]
  have ho (r : Fin 3) (x : HexCoord) : fatPatternSymbolNeighbor x r = x + o r := by
    fin_cases r <;> simp [o, fatPatternSymbolNeighbor]
  let row (x : HexCoord) := ∑ r : Fin 3, ‖majorant (fatPatternSymbolNeighbor x r)‖
  have hrow (x : HexCoord) : 0 ≤ row x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hshift (r : Fin 3) : Summable (fun x =>
      firstIntegrationSpatialWeight a x * ‖majorant (fatPatternSymbolNeighbor x r)‖) := by
    simp_rw [ho]
    exact firstIntegration_weightedSummable_shift (by positivity [a]) hsum (o r)
  have hsumRow : Summable (fun x => firstIntegrationSpatialWeight a x * row x) := by
    simpa only [row, Fin.sum_univ_three, mul_add] using
      ((hshift 0).add (hshift 1)).add (hshift 2)
  let mass := ∑' x, firstIntegrationTreeSpatialWeight a x * row x
  have htree : Summable (fun x => firstIntegrationTreeSpatialWeight a x * row x) := by
    apply (hsumRow.mul_left (Real.exp a)).of_nonneg_of_le
      (fun x => mul_nonneg (Real.exp_pos _).le (hrow x))
    intro x
    exact (mul_le_mul_of_nonneg_right (firstIntegrationTreeSpatialWeight_le a (by positivity [a]) x)
      (hrow x)).trans_eq (mul_assoc _ _ _)
  have hmass₀ : 0 ≤ mass := tsum_nonneg (fun x => mul_nonneg (Real.exp_pos _).le (hrow x))
  refine ⟨D / s, mass + 1, row, by positivity, by positivity, hrow, htree, le_add_of_nonneg_right
    zero_le_one, ?_⟩
  intro i z
  have hdom (x : HexCoord) : ‖dressedSourceFastSpatialMatrixElement (family i) z x‖ ≤ ‖majorant x‖ := by
    rw [hnorm]
    exact hdecay i z x
  refine ⟨fun k => ?_, fun x => (hdom x).trans ?_, ?_⟩
  · have h := hfastJet i z k 0 0
    change ‖shellMultiPartial (movingFastCovarianceSymbol (sourceFastSetup (family i) z)) (0, 0) k‖ ≤
      ((1 + 2 * C) * (δ * s)⁻¹) * _ * _ at h
    rw [hAmp] at h
    simpa [shellMultiPartial, shellPartialXIterate, shellPartialYIterate] using h
  · simpa [row, fatPatternSymbolNeighbor] using
      (Finset.single_le_sum (f := fun r : Fin 3 => ‖majorant (fatPatternSymbolNeighbor x r)‖)
        (fun r _ => norm_nonneg _) (Finset.mem_univ (0 : Fin 3)))
  · intro J u hu x
    calc
      _ ≤ ∑ r ∈ J, ‖u r * dressedSourceFastSpatialMatrixElement (family i) z
          (fatPatternSymbolNeighbor x r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ J, ‖majorant (fatPatternSymbolNeighbor x r)‖ := by
        apply Finset.sum_le_sum
        intro r hr
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hu r hr)).trans (hdom _)
      _ ≤ row x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
        (fun _ _ _ => norm_nonneg _)

end TiltedIsing.Impl.Transfer
