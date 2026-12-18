-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCutoffSuccessor
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePreparedBranchLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneBranchEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCutoffContact
import TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SmallDiscCarry
import TiltedIsing.Impl.Reference.PositionStepRatioRun

/-! # The grouped plane Taylor branches under moving words -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The grouped ordinary cut specializes the moving Taylor-branch limit
at zero source degree. The outgoing ratio varies with the cutoff, and
all finite-measure and norm conditions on the sequence may hold on a tail. -/
theorem selectedStagedPlaneBranch_tendsto_of_movingWordVariation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (κ : ℝ),
      0 < κ → κ ≤ κ₀ → ∀ {ι : Type} (l : Filter ι) (z a : ι → ℂ) (z₀ a₀ : ℂ)
        (U : ι → SelectedPlaneWords) (V : SelectedPlaneWords) (M : SelectedScalarInputWord → ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let R := stagedScale j
      let word (Y : SelectedPlaneWords) (q : SelectedScalarInputWord) := Y q.1.val 0 q.2 Fin.elim0
      let mass {f : ℕ} (r : ℝ) (μ : VM f 0) := ∫⁻ y, referencePlanar_steinerWeight κ (r • y) ∂μ.variation
      (∀ q, M q < ⊤) → ‖z₀‖ ≤ 1/4 → ‖a₀‖ ≤ 2 → Tendsto z l (𝓝 z₀) → Tendsto a l (𝓝 a₀) →
      (∀ q, mass R (word V q) ≤ M q) →
      (∀ᶠ t in l, ‖z t‖ ≤ 1/4 ∧ ‖a t‖ ≤ 2 ∧ ∀ q, mass R (word (U t) q) ≤ M q) →
      (∀ q, Tendsto (fun t => mass R (word (U t) q - word V q)) l (𝓝 0)) →
      ∀ (p : Σ r, FiniteWindowGroupedCutIndex r),
        let K := finiteWindowGroupedCut p.2.1 p.2.2
        let dirs := fun k => selectedPlaneDirections ∘ (p.2.1 k).2
        let cut (z' : ℂ) (Y : SelectedPlaneWords) :=
          finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z') Y p.2
        let trim := K.trim dirs (nativePositionSourceDegree_le 0)
        IsFiniteMeasure (cut z₀ V).variation →
        (∀ᶠ t in l, IsFiniteMeasure (cut (z t) (U t)).variation) →
        ∀ k : trim.Branch,
          Tendsto (fun t => mass (R/2)
            (a t^(K.degree/2) • trim.measure nativePositionTrimGeometryP (cut (z t) (U t)) k -
              a₀^(K.degree/2) • trim.measure nativePositionTrimGeometryP (cut z₀ V) k)) l (𝓝 0) := by
  classical
  obtain ⟨κ₀,hκ₀,H⟩ := selectedPositionPlaneRetainedSubset_preparedBranch_tendsto_of_movingWords P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i j κ hκ hκcap ι l z a z₀ a₀ U V M D R word mass hM hz₀ ha₀ hz ha hV hGuard hDiff
    p K dirs cut trim hFin₀ hFin k
  let cap := ∑ h : Fin (p.1+1), M (p.2.1 h)
  have hCap : cap < ⊤ := ENNReal.sum_lt_top.mpr fun h _ => hM (p.2.1 h)
  have hBound (h : Fin (p.1+1)) : M (p.2.1 h) ≤ cap :=
    Finset.single_le_sum (f := fun k => M (p.2.1 k)) (fun _ _ => zero_le) (Finset.mem_univ h)
  let ok (t : ι) := ‖z t‖ ≤ 1/4 ∧ ‖a t‖ ≤ 2 ∧ (∀ q, mass R (word (U t) q) ≤ M q) ∧
    IsFiniteMeasure (cut (z t) (U t)).variation
  have hOK : ∀ᶠ t in l, ok t := (hGuard.and hFin).mono fun _ ⟨⟨hz,ha,hU⟩,hFin⟩ => ⟨hz,ha,hU,hFin⟩
  let z' t := if ok t then z t else z₀
  let a' t := if ok t then a t else a₀
  let U' t := if ok t then U t else V
  have hz' : Tendsto z' l (𝓝 z₀) := hz.congr' (hOK.mono fun _ h => (if_pos h).symm)
  have ha' : Tendsto a' l (𝓝 a₀) := ha.congr' (hOK.mono fun _ h => (if_pos h).symm)
  have haGuard (t : ι) : ‖a' t‖ ≤ 2 := by
    by_cases ht : ok t
    · simpa only [a',if_pos ht] using ht.2.1
    · simpa only [a',if_neg ht] using ha₀
  have hDiff' (q : SelectedScalarInputWord) :
      Tendsto (fun t => mass R (word (U' t) q - word V q)) l (𝓝 0) := by
    refine (hDiff q).congr' ?_
    exact hOK.mono fun t ht => by simp only [U',if_pos ht]
  have hF (t : ι) : IsFiniteMeasure (cut (z' t) (U' t)).variation := by
    by_cases ht : ok t
    · simpa only [z',U',if_pos ht] using ht.2.2.2
    · simpa only [z',U',if_neg ht] using hFin₀
  have hFree : ‖nativeStepRatio D 0 j‖ ≤ 1/4 := by
    have h : 1 + nativeStepRatio D 0 j = 1 := nativeDivisor_zero_coupling D j
    rw [add_eq_left] at h
    rw [h,norm_zero]
    norm_num
  have h := H i 0 j κ hκ hκcap K 0 dirs
    (fun h k => selectedPlaneDirections_length_le_two ((p.2.1 h).2 k))
    (fun h => ⟨.inl ⟨0,(p.2.1 h).1.property.2⟩⟩) (by omega : (0 : ℕ) ≤ 2)
    (Fin.elim0 : Fin 0 → Σ h : Fin (p.1+1), Fin 0)
    (fun _ => 1) ((p.1+1 : ℂ)⁻¹) l z' z₀ a' a₀
    (fun t h => word (U' t) (p.2.1 h)) (fun h => word V (p.2.1 h))
    cap hCap hFree hz₀ hz'
    (hOK.mono fun _ h => by simpa only [z',if_pos h] using h.1)
    haGuard ha₀ ha' (fun h => (hV _).trans (hBound h))
    (hOK.mono fun _ h k => by
      simpa only [U',if_pos h,mass,R,stagedScale] using (h.2.2.1 (p.2.1 k)).trans (hBound k))
    (fun h => hDiff' (p.2.1 h)) hF k
  refine h.congr' ?_
  exact hOK.mono fun _ h => by
    simp only [z',a',U',if_pos h]
    rfl

private theorem ordinaryAllocatedWordIndex {r : ℕ} (k : Fin (r+1)) (q : SelectedScalarInputWord) :
    finiteWindowAllocatedInputIndex Fin.elim0 (Fin.elim0 : Fin 0 → Fin (r+1)) k q =
      ⟨q.1.val,0,q.2,Fin.elim0⟩ := by
  let alloc : Fin 0 → Fin (r+1) := Fin.elim0
  let idx (m : ℕ) (χ : Fin m → Fin 3) : PlaneInputIndex := ⟨q.1.val,m,q.2,χ⟩
  have hidx {m : ℕ} (hm : m = 0) (χ : Fin m → Fin 3) : idx m χ = idx 0 Fin.elim0 := by
    subst m
    congr 1
    exact Subsingleton.elim _ _
  exact hidx (m := finiteWindowAllocationDegree alloc k) Fintype.card_eq_zero _

/-- A single price on incoming plane words supplies the raw and Taylor
branch envelopes for the cutoff-free successor. The signed atom and
Taylor branch paths use the same incoming and outgoing ratios. -/
theorem selectedStagedPlaneWordLimit_succ_of_movingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ Γ θ : ℝ, 0 < κ₀ ∧ 1 ≤ Γ ∧ 0 < θ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (κ A : ℝ),
      0 < κ → κ ≤ κ₀ → 16*Real.sqrt Γ ≤ A →
      ∀ {ι : Type} (l : Filter ι) [l.IsCountablyGenerated] (z Z : ι → ℂ) (z₀ Z₀ : ℂ)
        (U : ι → SelectedPlaneWords) (V : SelectedPlaneWords)
        (u : ι → ∀ q : SectorWord 0, VM q.1 0) (M : PlaneInputIndex → ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let R := stagedScale j
      let x := ∑' q, envelopeActivity A 1 j M q
      let atom (z Z : ℂ) (Y : SelectedPlaneWords) (lab : NativePositionLocalLabel 0) :=
        (∑' p, finiteWindowGroupedPlaneOrdinaryContact D z (1+Z) j Y lab p) - finiteWindowKineticContacts Z 0 lab
      let word (Y : SelectedPlaneWords) (q : SelectedScalarInputWord) := Y q.1.val 0 q.2 Fin.elim0
      let mass {f : ℕ} (r : ℝ) (μ : VM f 0) := ∫⁻ y, referencePlanar_steinerWeight κ (r • y) ∂μ.variation
      (∀ q, M q < ⊤) → x < ⊤ → ENNReal.ofReal θ*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      ‖z₀‖ ≤ 1/201 → ‖Z₀‖ ≤ 1/201 → Tendsto z l (𝓝 z₀) → Tendsto Z l (𝓝 Z₀) →
      (∀ᶠ t in l, ‖z t‖ ≤ 1/201 ∧ ‖Z t‖ ≤ 1/201) →
      (∀ q, mass R (word V q) ≤ M ⟨q.1.val,0,q.2,Fin.elim0⟩) →
      (∀ᶠ t in l, ∀ q, mass R (word (U t) q) ≤ M ⟨q.1.val,0,q.2,Fin.elim0⟩) →
      (∀ q, Tendsto (fun t => mass R (word (U t) q - word V q)) l (𝓝 0)) →
      (∀ᶠ t in l, StagedOrdinaryGroupedPlaneStep D (z t) (1+Z t) j (U t)
        (atom (z t) (Z t) (U t)) (u t)) →
      ∃ v : ∀ q : SectorWord 0, VM q.1 0,
        StagedOrdinaryGroupedPlaneStep D z₀ (1+Z₀) j V (atom z₀ Z₀ V) v ∧
        ∀ q : SelectedScalarInputWord, Tendsto (fun t =>
          mass (stagedScale (j+1)) (u t ⟨q.1.val,q.2,Fin.elim0⟩ - v ⟨q.1.val,q.2,Fin.elim0⟩)) l (𝓝 0) := by
  obtain ⟨κS,hκS,HS⟩ := selectedStagedPlaneWordLimit_succ_of_branchLimits P
  obtain ⟨κL,hκL,HL⟩ := selectedStagedPlaneBranch_tendsto_of_movingWordVariation P
  obtain ⟨B,ΓB,κB,hB,hΓB,hκB,HB⟩ := selectedStagedPlaneBranchEnvelope_of_wordPrice P
  obtain ⟨E,ΓE,κE,hE,hΓE,hκE,HE⟩ := finiteWindowGroupedPlaneRawEnvelope_of_wordPrice P
  let θB := 2*(B/ΓB)
  let θE := 2*(E/ΓE)
  let κ₀ := min (min κS κL) (min κB κE)
  let Γ := max ΓB ΓE
  let θ := max θB θE
  have hθB : 0 < θB := mul_pos (by norm_num) (div_pos hB (zero_lt_one.trans_le hΓB))
  refine ⟨κ₀,Γ,θ,lt_min (lt_min hκS hκL) (lt_min hκB hκE),
    hΓB.trans (le_max_left ..),hθB.trans_le (le_max_left ..),?_⟩
  intro i j κ A hκ hc hA ι l hl z Z z₀ Z₀ U V u M D R x atom word mass
    hM hx hSmall hz₀ hZ₀ hz hZ hGuard hV hU hDiff hStep
  let a := A/2
  have hΓ : 1 ≤ Γ := hΓB.trans (le_max_left ..)
  have hAp : 0 < A := (mul_pos (by norm_num) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hA
  have ha : 0 < a := half_pos hAp
  have hDegree : a+A/4 ≤ A := by dsimp [a]; linarith
  have hRes (γ : ℝ) (hγ : 1 ≤ γ) (hg : γ ≤ Γ) : γ ≤ (A/4)^2 ∧ a+4*Real.sqrt γ ≤ A := by
    have h := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg) (by norm_num : 0 ≤ (16 : ℝ))).trans hA
    have h₀ := Real.sqrt_nonneg γ
    refine ⟨?_,by dsimp [a]; linarith⟩
    rw [← Real.sq_sqrt (zero_le_one.trans hγ)]
    exact pow_le_pow_left₀ h₀ (by linarith) _
  obtain ⟨hGramB,hResB⟩ := hRes ΓB hΓB (le_max_left ..)
  obtain ⟨hGramE,hResE⟩ := hRes ΓE hΓE (le_max_right ..)
  have hSmallB := (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left θB θE)) (show 2*x ≤ 2*x from le_rfl)).trans hSmall
  have hSmallE := (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right θB θE)) (show 2*x ≤ 2*x from le_rfl)).trans hSmall
  obtain ⟨raw,hRaw,HR⟩ := HE i κ a A j M hκ.le (hc.trans ((min_le_right ..).trans (min_le_right ..)))
    ha hAp hDegree hGramE hResE hM hx hSmallE
  obtain ⟨branches,hBranches,HP⟩ := HB i κ a A a j M hκ
    (hc.trans ((min_le_right ..).trans (min_le_left ..))) ha hAp ha.le hDegree hGramB hResB hM hx hSmallB
  have hAlloc (Y : SelectedPlaneWords)
      (hY : ∀ q, mass R (word Y q) ≤ M ⟨q.1.val,0,q.2,Fin.elim0⟩)
      (r : ℕ) (p : FiniteWindowGroupedCutIndex r) (k : Fin (r+1)) :
      mass R (word Y (p.1 k)) ≤ M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k)) := by
    rw [ordinaryAllocatedWordIndex]
    exact hY _
  have hQuarter : (1/201 : ℝ) < 1/4 := by norm_num
  have hInv (c : ℂ) (h : ‖c‖ ≤ 1/201) : ‖(1+c)⁻¹‖ ≤ 2 :=
    (norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small h)).trans (by norm_num)
  have hDegreeInv (c : ℂ) (h : ‖c‖ ≤ 1/201) : a * Real.sqrt (‖(1+c)⁻¹‖/2) ≤ a := by
    calc
      a * Real.sqrt (‖(1+c)⁻¹‖/2) ≤ a * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ ha.le
        exact (Real.sqrt_le_sqrt (by linarith [hInv c h])).trans_eq Real.sqrt_one
      _ = a := mul_one a
  have hζ₀ : 1+Z₀ ≠ 0 := by
    intro h
    have he : Z₀ = -1 := by linear_combination h
    rw [he,norm_neg,norm_one] at hZ₀
    norm_num at hZ₀
  have hRawLimit := HR z₀ V (hz₀.trans_lt hQuarter) (hAlloc V hV)
  have hBranchLimit := HP z₀ (1+Z₀) V (hz₀.trans_lt hQuarter) (hDegreeInv Z₀ hZ₀) (hAlloc V hV)
  have hRawMove := (hGuard.and hU).mono fun t ⟨hRatio,hWords⟩ =>
    HR (z t) (U t) (hRatio.1.trans_lt hQuarter) (hAlloc (U t) hWords)
  have hBranchMove := (hGuard.and hU).mono fun t ⟨hRatio,hWords⟩ =>
    HP (z t) (1+Z t) (U t) (hRatio.1.trans_lt hQuarter) (hDegreeInv (Z t) hRatio.2) (hAlloc (U t) hWords)
  refine HS i j κ a a hκ (hc.trans ((min_le_left ..).trans (min_le_left ..))) ha ha
    l z Z z₀ Z₀ U V u (fun q => M ⟨q.1.val,0,q.2,Fin.elim0⟩) (hz₀.trans hQuarter.le) hz
    (hGuard.mono fun _ h => h.1.trans hQuarter.le) hζ₀ hZ (fun _ => hM _)
    hV hU hDiff hStep raw branches hRaw hBranches hRawMove
    (by simpa only [stagedScale_succ] using hBranchMove)
    (by simpa only [stagedScale_succ] using hBranchLimit) ?_
  intro b
  let p := b.1
  let K := finiteWindowGroupedCut p.2.1 p.2.2
  let d := K.directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
  let cut (z' : ℂ) (Y : SelectedPlaneWords) :=
    finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z') Y p.2
  have hFinite (z' : ℂ) (Y : SelectedPlaneWords)
      (h : nativePositionPlaneLabelMass κ a R d (cut z' Y) ≤ raw p) :
      IsFiniteMeasure (cut z' Y).variation := by
    have hMass : nativeJetPlaneFamilyMass (fun _ : Unit => K.degree) κ a R R
        (fun _ => d) (fun _ => cut z' Y) < ⊤ := by
      simpa only [nativeJetPlaneFamilyMass,tsum_fintype,Finset.univ_unique,Finset.sum_singleton,nativePositionPlaneLabelMass]
        using h.trans_lt ((ENNReal.le_tsum (f := raw) p).trans_lt hRaw)
    exact isFiniteMeasure_variation_of_planeFamilyMass_lt_top (fun _ : Unit => K.degree)
      (fun _ => K.degree_pos) κ a R R hκ.le ha (stagedScale_pos j) (fun _ => d)
      (fun _ => cut z' Y) hMass ()
  have h := HL i j κ hκ (hc.trans ((min_le_left ..).trans (min_le_right ..)))
    l z (fun t => (1+Z t)⁻¹) z₀ (1+Z₀)⁻¹ U V (fun q => M ⟨q.1.val,0,q.2,Fin.elim0⟩)
    (fun _ => hM _) (hz₀.trans hQuarter.le) (hInv Z₀ hZ₀) hz
    ((tendsto_const_nhds.add hZ).inv₀ hζ₀) hV
    ((hGuard.and hU).mono fun t h => ⟨h.1.1.trans hQuarter.le,hInv _ h.1.2,h.2⟩)
    hDiff p (hFinite z₀ V (hRawLimit p))
    (hRawMove.mono fun t h => hFinite (z t) (U t) (h p)) b.2
  simpa only [stagedScale_succ, nativePositionTrimFamily] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
