-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedStepTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedHistorySupport
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedSuccessor
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorRestartMemory
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioUpperEndpoint
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorEraseTop
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingPretrim
import TiltedIsing.Impl.RG.JetKernelTreeSeriesAlgebra
import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit
import TiltedIsing.Impl.RG.JetKernelTrimLocal
import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalSupport
import TiltedIsing.Impl.RG.ReferencePlanarActualSourceShell
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Recursion of the zero-upper-endpoint symbol comparison -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem foldedRecursive_seed_zero (E : InfraredShellData) (w z : ℕ → ℝ)
    (line cut : ℕ) (hz : |z 1| ≤ 1 / 96) :
    let S := printedFixedRatioFoldedProjectionCut E 0 w z false 1 line cut
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    JetKernel.tsum (S.inherit ζ 0).term = JetKernel.zero chartCellFermi := by
  intro S ζ
  let I := printedPreparedShellOneSeed E 0 (z 1)
  change JetKernel.tsum I.term = JetKernel.zero chartCellFermi
  apply JetKernel.ext_value
  funext n α q
  have h (i : I.Ix) : (I.term i).value n α q = 0 := by
    have he : I.term i = JetKernel.zero chartCellFermi := printedPreparedShellOneSeed_term_zero E (z 1) hz i
    rw [he]; rfl
  change (∑' i : I.Ix, (I.term i).value n α q) = 0
  simp only [h, tsum_zero]

private theorem foldedRecursive_physical_seed_zero (D : AdaptedInfraredCutoffData)
    (u z : ℕ → ℝ) (hu : u 0 = 0) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    ((criticalCanonicalReferenceUnrescaled D u z 0).normalize (1 + (z 1 : ℂ))).trim D.shell 1 =
      JetKernel.zero D.shell.p := by
  intro sampling
  let _ : JetSamplingKernel := sampling
  have hn : (JetKernel.zero D.shell.p).normalize (1 + (z 1 : ℂ)) = JetKernel.zero D.shell.p := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize, JetKernel.zero]
  rw [canonicalReferenceRaw_zero_of_top_zero D u z hu, hn]
  exact zero_trim D.shell _ _

private theorem foldedRecursive_insert_tsum {p : Fin 2 → Momentum} (R : KernelRoots p) (B : JetKernel p)
    {κ b s : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hN : (∑' i, ((R.insert B).term i).normAt κ b s) < ⊤) :
    JetKernel.tsum (R.insert B).term = B.add (JetKernel.tsum R.term) := by
  have h := jetKernelTree_coefficient_summable_all (R.insert B).term κ b s hb hs hN
  have hR n a x : Summable (fun i : R.Ix => (R.term i).value n a x) :=
    (h n a x).comp_injective Sum.inr_injective
  have he : JetKernel.tsum (fun _ : Unit => B) = B := by
    apply JetKernel.ext_value
    funext n a x
    change (∑' _ : Unit, B.value n a x) = _
    rw [tsum_fintype, Fintype.sum_unique]
  exact (jetKernelTree_tsum_sum (fun _ : Unit => B) R.term
    (fun _ _ _ => (hasSum_fintype _).summable) hR).trans (congrArg (fun K => K.add (JetKernel.tsum R.term)) he)

private theorem foldedRecursive_lower_normalMass {p : Fin 2 → Momentum} {I : Type*}
    (K : I → JetKernel p) {κ κ₀ b s : ℝ} (hs : 0 ≤ s) (hκ : κ ≤ κ₀) :
    (∑' i, (K i).normAt κ b s) ≤ ∑' i, (K i).normAt κ₀ b s :=
  ENNReal.tsum_le_tsum fun i => (K i).normAt_le_of_spatialWeight_le hs hκ

/-- On every eligible physical resize the original addressed folded recursion
transports at all depths to the Taylor zero-seed recursion under the
physical input budget and shell controls. The folded activity radius
is chosen before the chart, its resize and the depth. -/
theorem printedFixedRatioFoldedRecursive_childTransport_of_physicalControl
    (E : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (D : AdaptedInfraredCutoffData) (cutoff : {x : ℝ // 0 < x})
      (hcutoff : cutoff.val ≤ (physicalNativeShellChart D).shell.dStar.val) {κ' b' c₁' cΓ' x' : ℝ},
      0 < κ' → 0 < b' → 0 ≤ x' → c₁' / cΓ' * x' ≤ 1 →
      (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ' / b') ≤ 1) →
      let D' := criticalResizeCutoff (physicalNativeShellChart D) cutoff hcutoff
      ∀ (u z : ℕ → ℝ) (η : ℝ), 0 ≤ η → η ≤ r → z 0 = 0 →
      (∀ k, |4 * u k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      let Δ := |D'.A.toLinearEquiv.toLinearMap.det|
      let v : ℕ → ℝ := fun k => Δ * Function.update u 0 0 k
      let g (k : ℕ) := sourceRGShellPairing D' (criticalComplexShells D' (fun k => (z k : ℂ)) true k)
      let V (k : ℕ) : JetKernel D'.shell.p :=
        let _ : JetSamplingKernel := jetF54SamplingKernel D'
        (jetKernelCanonicalIntegration (criticalCanonicalReferencePairing D' z)).flowInput
          D'.shell (criticalCanonicalReadoutHistory v z k) (JetKernel.zero D'.shell.p) k
      (∀ k, Nonempty (JetKernelTreeShellControl (g k) κ' (infraredScale D'.shell k) c₁' cΓ')) →
      (∀ k, (V k).normAt κ' b' (infraredScale D'.shell k) ≤ ENNReal.ofReal x') →
      (∀ k, (V k).ExactMomentumSupport (jetEnlargedSamplingRadius D' k)) →
      ∀ (j line cut : ℕ), j + 1 < line → j + 1 < cut →
        let S := printedFixedRatioFoldedProjectionCut E 0 (fun k => 4 * u k) z false 1 line cut
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        FoldedTaylorChildTransport D' E (j + 1)
          (JetKernel.tsum ((S.input ζ j).contract (S.pair (j + 1))).term)
          (printedFixedRatioTaylorZeroSeedV2 D' u z j) := by
  obtain ⟨κ₀, b, A, r, c₁, cΓ, hκ₀, _, hb, hA, hr, _, _, hreserve, HM⟩ :=
    printedFixedRatioFoldedTransportMass_uniform E (show 0 < (1 : ℝ) by norm_num)
  obtain ⟨e, he, HS⟩ := printedFixedRatioFolded_inherit_exactMomentumSupport_uniform E
  refine ⟨min r e, lt_min hr he, ?_⟩
  intro D cutoff hcutoff κ' b' c₁' cΓ' x' hκ' hb' hx' hSmall' hreserve' D'
  intro u z η hη hηe hz hw hguard Δ v g W hG hM hE j line cut hline hcut S ζ
  obtain ⟨cap, hcap, HSucc⟩ := printedFixedRatioFolded_inherit_succ_childTransport_of_masses D' E
  let κ := min cap κ₀
  have hκ : 0 < κ := lt_min hcap hκ₀
  have hκcap : κ ≤ cap := min_le_left _ _
  have hκle : κ ≤ κ₀ := min_le_right _ _
  let _ : JetSamplingKernel := jetF54SamplingKernel D'
  let G := jetKernelCanonicalIntegration g
  let w (k : ℕ) : ℝ := 4 * u k
  let I (j : ℕ) : JetKernel D'.shell.p :=
    ((criticalCanonicalReferenceUnrescaled D' v z j).normalize (ζ (j + 1))).trim D'.shell (j + 1)
  let U (j : ℕ) := x110CanonicalInput D' v z (j + 1)
  have hv : v 0 = 0 := by simp [v]
  have hvpos (k : ℕ) (hk : k ≠ 0) : v k = Δ * u k := by simp [v, Function.update_of_ne hk]
  have hζ (k : ℕ) : ‖ζ k - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hguard k
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hres (ν : ℂ) (hν : ‖ν - 1‖ ≤ 1 / 96) :
      (2 * ‖ν‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow]
    exact hreserve ν hν
  have hIF (k : ℕ) : (I k).FiniteAt κ' b' (infraredScale D'.shell (k + 1)) :=
    x110CanonicalInput_irr_succ D' v z k ((hM (k + 1)).trans_lt ENNReal.ofReal_lt_top)
  have hUI (k : ℕ) : U k = (jetLocalQuartic D'.shell.p ((Δ : ℂ) * (u (k + 1) : ℂ))).add (I k) := by
    change x110CanonicalInput D' v z (k + 1) = _
    rw [x110CanonicalInput_eq_succ D' v z k, hvpos (k + 1) (by omega), Complex.ofReal_mul]
  have hStep (k : ℕ) (hl : k + 1 < line) (hc : k + 1 < cut)
      (hI : FoldedTaylorChildTransport D' E (k + 1) (JetKernel.tsum (S.inherit ζ k).term) (I k)) :
      let l := k + 1
      let V := S.input ζ k
      let O := V.contract (S.pair l)
      FoldedTaylorChildTransport D' E l (JetKernel.tsum O.term) (G.integration l (U k)) ∧
      (k + 2 < cut → FoldedTaylorChildTransport D' E (k + 2)
        (JetKernel.tsum (S.inherit ζ (k + 1)).term) (I (k + 1))) := by
    intro l V O
    let s := infraredScale E l
    let t := infraredScale E (k + 2)
    let s' := infraredScale D'.shell l
    let t' := infraredScale D'.shell (k + 2)
    let R := S.inherit ζ k
    let B := preparedParentPrintedQuarticKernel E l ((4 * u l : ℝ) : ℂ)
    let J := jetLocalQuartic D'.shell.p ((Δ : ℂ) * (u l : ℂ))
    let K := JetKernel.tsum V.term
    let F := (G.selfPart l (U k)).add (G.branchingPart l (U k))
    have hs : 0 < s := div_pos E.dStar.property (by positivity)
    have ht : 0 < t := div_pos E.dStar.property (by positivity)
    have hs' : 0 < s' := div_pos D'.shell.dStar.property (by positivity)
    have ht' : 0 < t' := div_pos D'.shell.dStar.property (by positivity)
    have ht'₂ : t' = s' / 2 := infraredScale_succ D'.shell l
    obtain ⟨_, ⟨GF⟩, hSmall, hV₀, hO₀, hFast₀⟩ := HM η hη (hηe.trans (min_le_left _ _)) w z hw hguard line cut k
    have hV : (∑' i, (V.term i).normAt κ b s) ≤ ENNReal.ofReal (A * η) :=
      (foldedRecursive_lower_normalMass V.term hs.le hκle).trans hV₀
    have hO : (∑' i, (O.term i).normAt κ b t) < ⊤ :=
      (foldedRecursive_lower_normalMass O.term ht.le hκle).trans_lt hO₀
    let Z (i : PrintedFastIx V.Ix) := (O.term (.inr i)).normalize (ζ (k + 2))
    have hFast : (∑' i, (wickJoinedReweight (Z i) κ s).pretrimNorm κ b s) < ⊤ :=
      (ENNReal.tsum_le_tsum fun i => joinedPretrim_mono (Z i) hs.le hκle).trans_lt hFast₀
    have hKV : (∑' i, (V.term i).normAt κ b s) < ⊤ := hV.trans_lt ENNReal.ofReal_lt_top
    have hBterm : S.fresh l = B := by
      simp only [S, B, printedFixedRatioFoldedProjectionCut, printedFixedRatioFoldedLineCut,
        printedFixedRatioFoldedLineSchedule, printedFixedRatioFreshCut, ite_eq_right (show ¬ l < 1 by omega)]
    have hVTerm : V = R.insert B := congrArg (fun Q => R.insert Q) hBterm
    have hVR : (∑' i, ((R.insert B).term i).normAt κ b s) < ⊤ := by rw [← hVTerm]; exact hKV
    have hParts : B.normAt κ b s + (∑' i, (R.term i).normAt κ b s) < ⊤ := by
      change (∑' i : Unit ⊕ R.Ix, (Sum.elim (fun _ : Unit => B) R.term i).normAt κ b s) < ⊤ at hVR
      rw [ENNReal.summable.tsum_sum ENNReal.summable] at hVR
      simpa only [Sum.elim_inl, Sum.elim_inr, tsum_fintype, Fintype.sum_unique] using hVR
    obtain ⟨hB, hR⟩ := ENNReal.add_lt_top.mp hParts
    have hsumK : K = B.add (JetKernel.tsum R.term) := by
      change JetKernel.tsum V.term = _
      rw [hVTerm]
      exact foldedRecursive_insert_tsum R B hb₀ hs hVR
    have hJ : J.FiniteAt κ' b' s' := by
      have hSite : J.IsOnsite := JetKernel.onsite_isOnsite _ _ _ _ _ _ _ _
      exact hSite.finiteAt_of_degree_bound 4 (fun n a x hn => by
        simp [J, jetLocalQuartic, JetKernel.onsite, show n ≠ 4 by omega]) κ' b' s'
    have hFresh : FoldedTaylorChildTransport D' E l B J := by
      dsimp only [B, J]
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      exact foldedTaylorFresh_childTransport D' E (by omega) _
    have hInput : FoldedTaylorChildTransport D' E l K (U k) := by
      rw [hsumK, hUI k]
      exact hFresh.add hI hκ.le hb₀ hs hκ'.le hb' hs' hB
        ((JetKernel.tsum_normAt_le R.term κ b s).trans_lt hR) hJ (hIF k)
    have hExactR (i : R.Ix) : (R.term i).ExactMomentumSupport (chartCellSamplingRadius E l) :=
      HS D η hη (hηe.trans (min_le_right _ _)) w z hz hw hguard line cut k hl hc i
    have hChargeR (i : R.Ix) : (R.term i).ReferenceFlavorNeutral :=
      printedFixedRatioFolded_inherit_referenceFlavorNeutral E w z (hguard 1) line cut k i
    have hExact (i : V.Ix) : (V.term i).ExactMomentumSupport (chartCellSamplingRadius E l) := by
      rcases i with _ | i
      · change (S.fresh l).ExactMomentumSupport (chartCellSamplingRadius E l)
        rw [hBterm]
        exact preparedParentPrintedQuarticKernel_exactMomentumSupport E (by omega) _
      · exact hExactR i
    have hCharge (i : V.Ix) : (V.term i).ReferenceFlavorNeutral := by
      rcases i with _ | i
      · change (S.fresh l).ReferenceFlavorNeutral
        rw [hBterm]
        exact preparedParentPrintedQuarticKernel_referenceFlavorNeutral E l _
      · exact hChargeR i
    have hGF : JetKernelTreeShellControl (S.pair l) κ s c₁ cΓ :=
      (referencePlanar_shellControl_mono GF hκ.le
        (hκle.trans (le_mul_of_one_le_right hκ₀.le (by norm_num : 1 ≤ Real.sqrt (Real.sqrt 2))))).some
    have hOut := printedFixedRatioFolded_rawOutput_childTransport_of_masses D cutoff hcutoff E w z hz
      k line cut hl (fun i _ => hguard i) hκ hb₀ hκ' hb' (hres 1 (by simp)) (hreserve' 1 (by simp))
      (mul_nonneg hA.le hη) hSmall hx' hSmall' hGF (hG l).some hV hO
      (JetKernel.ExactMomentumSupport.tsum_of_sum_normAt_lt_top V.term hκ.le hb₀ hs hExact hKV)
      (foldedTaylorFlavorNeutral_sum V.term hCharge) (U k) (hM l) (hE l)
      (x110CanonicalInput_flavorNeutral D' v z hz l) hInput
    refine ⟨hOut, ?_⟩
    intro hc'
    have hFn (ν : ℂ) (hν : ‖ν - 1‖ ≤ 1 / 96) : (F.normalize ν).FiniteAt κ' b' t' := by
      rw [ht'₂]
      exact foldedTaylorPhysical_fast_normalize_finiteAt_of_shellControl g l (U k) (hG l).some
        hb' ν hν (hreserve' ν hν) hx' hSmall' (hM l)
    have hF : F.FiniteAt κ' b' t' := by
      have h1 : F.normalize 1 = F := by
        apply JetKernel.ext_value
        funext n a x
        simp [JetKernel.normalize]
      rw [← h1]
      exact hFn 1 (by simp)
    have hUF : (U k).FiniteAt κ' b' t' := by
      rw [ht'₂]
      exact ((U k).normAt_half_le_pretrimNorm κ' b' s' hκ'.le hs'.le).trans_lt
        (((U k).pretrimNorm_le_twice_normAt κ' b' s' hb' hs').trans_lt
          (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ((hM l).trans_lt ENNReal.ofReal_lt_top)))
    let Y (i : PrintedFastIx V.Ix) := O.term (.inr i)
    have hRawFast : FoldedTaylorChildTransport D' E l (JetKernel.tsum Y) F :=
      printedFixedRatioFolded_fastOutput_childTransport_of_masses D' E S ζ k G (U k)
        hκ.le hb₀ ht hκ'.le hb' ht' hO hUF hF hInput hOut
    have hfn : FoldedTaylorChildTransport D' E (k + 2)
        (JetKernel.tsum (fun i => (Y i).normalize (ζ (k + 2)))) (F.normalize (ζ (k + 2))) := by
      rw [← JetKernel.normalize_tsum]
      exact (hRawFast.normalize (ζ (k + 2))).succ (by omega)
    have hIirr : (I k).IsIrrelevant := JetKernel.trim_isIrrelevant _ _ _
    have hIn : ((I k).normalize (ζ (k + 2))).FiniteAt κ' b' t' := by
      rw [ht'₂]
      exact (hIirr.carry_bound _ (hζ _) κ' b' s' hκ'.le hb'.le hs').trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hIF k))
    let Lc : JetLocalCoefficients := ⟨0, 0, (Δ : ℂ) * (u l : ℂ)⟩
    have hUloc : U k = (JetKernel.localize D'.shell.p s' Lc).add (I k) := by
      rw [hUI k]
      exact congrArg (fun L : JetKernel D'.shell.p => L.add (I k)) (by
        apply JetKernel.ext_value; funext n a x
        simp [Lc, l, JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite])
    have hTrim : I (k + 1) = ((I k).normalize (ζ (k + 2))).add
        ((F.normalize (ζ (k + 2))).trim D'.shell (k + 2)) := by
      have he := foldedTaylorPhysical_trim_integration_of_masses D'.shell G l (I k) Lc (ζ (k + 2))
        (s := s') (t := t') hκ' hb' ht' (jetF54SamplingKernel_valid D' (k + 2)) hIirr hIn
      have hF' : (((G.selfPart l ((JetKernel.localize D'.shell.p s' Lc).add (I k))).add
          (G.branchingPart l ((JetKernel.localize D'.shell.p s' Lc).add (I k)))).normalize (ζ (k + 2))).FiniteAt κ' b' t' :=
        hUloc ▸ hFn (ζ (k + 2)) (hζ _)
      have he' := he hF'
      rw [← hUloc] at he'
      rw [show I (k + 1) = (((G.integration l (U k)).normalize (ζ (k + 2))).trim D'.shell (k + 2)) from by
        unfold I; rw [x110CanonicalOutput_eq_complex D' v z hz l]; rfl]
      exact he'
    have hFt : ((F.normalize (ζ (k + 2))).trim D'.shell (k + 2)).FiniteAt κ' b' t' := by
      have he : ((F.normalize (ζ (k + 2))).trim D'.shell (k + 2)) =
          (I (k + 1)).add (((I k).normalize (ζ (k + 2))).smul (-1)) := by
        rw [hTrim]
        apply JetKernel.ext_value
        funext n a x
        simp only [JetKernel.add, JetKernel.smul]
        ring
      rw [he]
      exact (hIF (k + 1)).add (hIn.smul (-1)) ht'.le
    obtain ⟨_, _, _, hNext₀, _, _⟩ := HM η hη (hηe.trans (min_le_left _ _)) w z hw hguard line cut (k + 1)
    have hNext : (∑' i, ((S.input ζ (k + 1)).term i).normAt κ b t) ≤ ENNReal.ofReal (A * η) :=
      (foldedRecursive_lower_normalMass (S.input ζ (k + 1)).term ht.le hκle).trans hNext₀
    have hN : (∑' i, ((S.inherit ζ (k + 1)).term i).normAt κ b t) < ⊤ :=
      ((ENNReal.tsum_comp_le_tsum_of_injective Sum.inr_injective
        (fun i => ((S.input ζ (k + 1)).term i).normAt κ b t)).trans hNext).trans_lt ENNReal.ofReal_lt_top
    rw [hTrim]
    exact HSucc hκ hκcap hb hκ' hb' w z line cut k hc' hFast hN (I k) (F.normalize (ζ (k + 2)))
      hIn (hFn _ (hζ _)) hFt hI hfn
  have hInherited (k : ℕ) (hl : k + 1 < line) (hc : k + 1 < cut) :
      FoldedTaylorChildTransport D' E (k + 1) (JetKernel.tsum (S.inherit ζ k).term) (I k) := by
    induction k with
    | zero =>
      have hI0 : I 0 = JetKernel.zero D'.shell.p := foldedRecursive_physical_seed_zero D' v z hv
      rw [foldedRecursive_seed_zero E w z line cut (hguard 1), hI0]
      intro n α q _ _ _
      have hzero {p : Fin 2 → Momentum} (q : Fin (n + 1) → Momentum) :
          (JetKernel.zero p).symbol n α q = 0 := by
        have hv (m : Fin (n + 1) → JetMultiIndex) (x : RGAnchoredPositionTuple n) :
            (JetKernel.zero p).value (n + 1) (fun k => (α k, m k)) x.val = 0 := rfl
        simp only [JetKernel.symbol, hv, zero_mul, tsum_zero, Finset.sum_const_zero]
      rw [hzero, hzero, mul_zero]
    | succ k ih =>
      exact (hStep k (by omega) (by omega) (ih (by omega) (by omega))).2 (by omega)
  have h := (hStep j hline hcut (hInherited j hline hcut)).1
  rw [printedFixedRatioTaylorZeroSeedV2_eq_canonical_eraseTop D' u z j,
    show 1 + j = j + 1 by omega, x110CanonicalOutput_eq_complex D' v z hz (j + 1)]
  exact h

end TiltedIsing.Impl.Reference.GMT17Printed
