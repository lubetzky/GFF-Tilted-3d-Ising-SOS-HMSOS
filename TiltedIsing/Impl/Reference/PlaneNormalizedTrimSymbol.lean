-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneConservedQuadratic
public import TiltedIsing.Impl.Reference.PlaneQuarticLocalSum
public import TiltedIsing.Impl.Reference.PlaneTrimMassFromSource
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import Mathlib.Tactic

/-! # The normalized plane trim on the canonical receiving carrier -/

public section

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG

variable (D : AdaptedInfraredCutoffData) {I : Type*}
  (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool)
  (dirs : ∀ l, Fin (deg l) → List (Fin 2))
  (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)

private theorem chargedPlaneLocal_eq_zero (l : I) {N : ℕ} (α : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) (hneut : PlaneFlavourNeutral D (col l) ∨ U l = 0)
    (hα : ∑ i, referenceFlavorCharge (α i) ≠ 0) :
    planeLabelLoc D deg col dirs U N l α p = 0 := by
  classical
  rcases hneut with hneut | hzero
  · unfold planeLabelLoc
    split_ifs with hd
    · apply Finset.sum_eq_zero
      intro π _
      have hm (h : ∀ x, planeColourOfLabel D (α (π (Fin.cast hd x))) = col l x) :
          False := by
        apply hα
        rw [← Equiv.sum_comp ((finCongr hd).trans π) (fun i => referenceFlavorCharge (α i))]
        change ∑ x, referenceFlavorCharge (α (π (Fin.cast hd x))) = 0
        have hc (x : Fin (deg l)) : α (π (Fin.cast hd x)) = labelOfColour D (col l x) := by
          rw [← h x, labelOfColour_planeColourOfLabel]
        unfold PlaneFlavourNeutral at hneut
        simpa only [hc] using hneut
      simp [iff_false_intro hm]
    · rfl
  · exact planeLabelLoc_of_zero D deg col dirs U N l hzero α p

private theorem neutralPhysicalMomentum_ray {N : ℕ} (α : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) (hα : ∑ i, referenceFlavorCharge (α i) = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α p i = 0) (t : ℝ) :
    ∑ i, infraredPhysicalMomenta D.shell.p α (fun i => t • p i) i = 0 := by
  rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hα,
    zero_add] at hcons ⊢
  change (∑ i, jetLabelSign (α i) • (t • p i)) = 0
  simp_rw [smul_comm (jetLabelSign (α _)) t, ← Finset.smul_sum]
  change t • jetQuasiMomentum α p = 0
  rw [hcons, smul_zero]

private theorem inwardPlaneRay {N : ℕ} (j : ℕ) (p : Fin N → ℝ × ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, momentumNorm (D.A (t • p i)) <
      2 * infraredScale D.shell j := by
  rw [Filter.eventually_all]
  intro i
  have hA : Continuous (fun t : ℝ => D.A (t • p i)) :=
    D.A.continuous.comp (continuous_id.smul continuous_const)
  have hF : Continuous (fun t : ℝ => momentumNorm (D.A (t • p i))) := by
    unfold momentumNorm
    exact ((hA.fst.pow 2).add (hA.snd.pow 2)).sqrt
  refine hF.continuousAt.eventually_lt continuousAt_const ?_
  simpa [momentumNorm] using
    mul_pos zero_lt_two (show 0 < infraredScale D.shell j from
      div_pos D.shell.dStar.property (by positivity))

/-- The signed local symbol of the parent rows on the conserved carrier.
The scale used by the canonical readout is independent of the scale used
to establish the plane moment bounds. -/
theorem planeLabelLoc_hasSum_of_symbolInv [Countable I]
    (K : JetKernel D.shell.p) (j : ℕ) (c : ℕ → ℂ) (hc : c 2 ≠ 0)
    (hInv : PlaneLeafSymbolInv D deg col dirs U j c K)
    (hNeutral : ∀ l, PlaneFlavourNeutral D (col l) ∨ U l = 0)
    (hNeutralK : K.ReferenceFlavorNeutral)
    {κ ρ s r R κK ρK sK : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hr : 0 < r)
    (hR : 0 ≤ R) (hmass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ s r dirs U < ⊤)
    (hsize : PlaneLabelSizeData D deg dirs U R)
    (hκK : 0 < κK) (hρK : 0 < ρK) (hsK : 0 < sK) (hK : K.FiniteAt κK ρK sK)
    (n : ℕ) (α : Fin (n+2) → Fin 4) (p : Fin (n+2) → ℝ × ℝ)
    (hp : ∀ i, momentumNorm (D.A (p i)) ≤ R)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α p i = 0) :
    HasSum (fun l => c (n+2) * planeLabelLoc D deg col dirs U (n+2) l α p)
      ((JetKernel.localize D.shell.p sK (K.localReadout sK)).symbol (n+1) α p) := by
  let _ (l : I) : IsFiniteMeasure (U l).variation := hsize.1 l
  by_cases hα : ∑ i, referenceFlavorCharge (α i) = 0
  · rcases n with _ | _ | _ | n
    · apply planeLabelLoc_weighted_hasSum_localize_of_conserved_quadraticRay
        D deg col dirs U hNeutral α p hcons hκ hρ hs hr hR hp hmass hsize (c 2) hc K
        _ hNeutralK hK hκK hρK hsK
      filter_upwards [inwardPlaneRay D j p] with t ht
      exact hInv 0 α (fun i => t • p i) ht (neutralPhysicalMomentum_ray D α p hα hcons t)
    · have hLoc (l : I) : planeLabelLoc D deg col dirs U 3 l α p = 0 := by
        classical
        unfold planeLabelLoc
        split_ifs with he
        · apply Finset.sum_eq_zero
          intro π _
          simp [planeTrimLocal, he]
        · rfl
      let L := JetKernel.localize D.shell.p sK (K.localReadout sK)
      have hL (a : Fin 3 → JetLeg) (x : Fin 3 → ℤ × ℤ) : L.value 3 a x = 0 :=
        L.support 3 a (fun h => (by decide : ¬ Even (3 : ℕ)) h.2.1) x
      change HasSum _ (L.symbol 2 α p)
      simp [hLoc, JetKernel.symbol, hL]
    · exact planeLabelLoc_quartic_hasSum_of_symbolInv D deg col dirs U K j sK c hInv
        α p (by simpa using neutralPhysicalMomentum_ray D α p hα hcons 0)
    · have hlarge : 4 < n + 3 + 2 := by omega
      have hLoc (l : I) : planeLabelLoc D deg col dirs U (n + 3 + 2) l α p = 0 := by
        classical
        unfold planeLabelLoc
        split_ifs with he
        · apply Finset.sum_eq_zero
          intro π _
          have h₂ : deg l ≠ 2 := by omega
          have h₄ : deg l ≠ 4 := by omega
          simp [planeTrimLocal, h₂, h₄]
        · rfl
      simp [hLoc, JetKernel.symbol, JetKernel.localize_value_eq_zero_of_four_lt _ _ _ _ hlarge]
  · have hLoc (l : I) := chargedPlaneLocal_eq_zero D deg col dirs U l α p (hNeutral l) hα
    have hL := JetKernel.localize_referenceFlavorNeutral D.shell.p sK (K.localReadout sK)
    rw [hL.symbol_eq_zero α p hα]
    simp [hLoc]

private theorem localize_normalized_readout {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (s : ℝ) (ζ : ℂ) :
    JetKernel.localize p s ((K.normalize ζ).localReadout s) =
      (JetKernel.localize p s (K.localReadout s)).normalize ζ := by
  let L := K.localReadout s
  let L' := (K.normalize ζ).localReadout s
  have he := K.localReadout_normalize ζ s
  have hn (w : Fin 2) : L'.nu w = ζ⁻¹ * L.nu w :=
    congrFun (congrArg Prod.fst he) w
  have hh (w a : Fin 2) : L'.slope w a = ζ⁻¹ * L.slope w a :=
    congrFun (congrFun (congrArg (fun x : JetFlowLocalVector => x.2.1) he) w) a
  have hl : L'.quartic = ζ⁻¹ ^ 2 * L.quartic :=
    congrArg (fun x : JetFlowLocalVector => x.2.2) he
  change JetKernel.localize p s L' = (JetKernel.localize p s L).normalize ζ
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.localize, JetKernel.normalize, JetKernel.add, JetKernel.finSum,
    jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, hn, hh, hl, mul_add, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro w _
      split_ifs with h <;> first
      | exact (mul_zero _).symm
      | rfl
      | rw [show n / 2 = 1 by omega, pow_one]; ring
    · apply Finset.sum_congr rfl
      intro w _
      split_ifs with h <;> first
      | exact (mul_zero _).symm
      | rfl
      | rw [show n / 2 = 1 by omega, pow_one]; ring
  · split_ifs with h <;> first
    | exact (mul_zero _).symm
    | rfl
    | rw [show n / 2 = 2 by omega, mul_assoc]

/-- The concrete trim branches represent the canonical normalized 
remainder on the next receiving region. The plane mass and the canonical
kernel finiteness justify the two signed series. -/
theorem planeLeafSymbolInv_normalized_trim [Countable I]
    (trim : ∀ l, NativePositionTrim (deg l) 0 (dirs l)) (ζ : ℂ) (hζ : ζ ≠ 0)
    (K : JetKernel D.shell.p) (j : ℕ) (c : ℕ → ℂ) (hc : ∀ n, c (n+2) ≠ 0)
    (hInv : PlaneLeafSymbolInv D deg col dirs U j c K)
    (hNeutral : ∀ l, PlaneFlavourNeutral D (col l) ∨ U l = 0)
    (hNeutralK : K.ReferenceFlavorNeutral)
    {κ ρ r Cscale R κK ρK : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hr : 0 < r)
    (hdeg : ∀ l, 0 < deg l) (hDirs : ∀ l i, (dirs l i).length ≤ 2)
    (hmass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ (r/2) r dirs U < ⊤)
    (hnormalizedMass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ (r/2) r dirs
      (fun l => (ζ⁻¹ ^ (deg l / 2)) • U l) < ⊤)
    (hR : 0 ≤ R) (hCscale : 1 ≤ Cscale) (hRs : planeSlotConst D * R ≤ Cscale * (r/2))
    (hρCscale : Cscale ^ 2 ≤ ρ) (hregion : 2 * infraredScale D.shell (j+1) ≤ R)
    (hκK : 0 < κK) (hρK : 0 < ρK)
    (hK : K.FiniteAt κK ρK (infraredScale D.shell (j+1)))
    (hKN : (K.normalize ζ).FiniteAt κK ρK (infraredScale D.shell (j+1))) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    ((K.normalize ζ).trim D.shell (j+1)).FiniteAt κK ρK (infraredScale D.shell (j+1)) →
    PlaneLeafSymbolInv D (fun x : TrimLabel deg dirs trim => deg x.1)
      (fun x => col x.1) (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) (j+1) c
      ((K.normalize ζ).trim D.shell (j+1)) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro htrim n α p hp hcons
  let s := infraredScale D.shell (j+1)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hpR i := (hp i).le.trans hregion
  have hpj (i) : momentumNorm (D.A (p i)) < 2 * infraredScale D.shell j := by
    have hs' : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
    refine (hp i).trans_le ?_
    rw [infraredScale_succ]
    linarith
  have hsize := planeLabelSizeData_of_planeMass D deg dirs U hκ.le hρ (half_pos hr)
    hdeg hDirs hmass.ne (R := R) hR hCscale hRs hρCscale
  let P := K.symbol (n+1) α p
  let V := (JetKernel.localize D.shell.p s (K.localReadout s)).symbol (n+1) α p
  have hP := hInv n α p hpj hcons
  have hRaw : HasSum (fun l => planeLabelTerm D deg col dirs U (n+2) l α p)
      ((c (n+2))⁻¹ * P) := by
    apply (hP.mul_left (c (n+2))⁻¹).congr_fun
    intro l
    rw [← mul_assoc, inv_mul_cancel₀ (hc n), one_mul]
  have hRead := planeLabelLoc_hasSum_of_symbolInv D deg col dirs U K j c (hc 0)
    hInv hNeutral hNeutralK hκ.le hρ (half_pos hr) hr hR hmass hsize
    hκK hρK hs hK n α p hpR hcons
  have hLocal : HasSum (fun l => planeLabelLoc D deg col dirs U (n+2) l α p)
      ((c (n+2))⁻¹ * V) := by
    apply (hRead.mul_left (c (n+2))⁻¹).congr_fun
    intro l
    rw [← mul_assoc, inv_mul_cancel₀ (hc n), one_mul]
  have hPlane := (planeLabelTrim_hasSum_of_pretrimMasses D deg col dirs U trim ζ
    κ ρ r Cscale R hκ hρ hr hdeg hDirs hmass.ne hnormalizedMass (n+2) α p hcons hζ
    hNeutral hRaw hR hCscale hRs hρCscale hpR).2.mul_left (c (n+2))
  have hPhys : SourceRGPhysicalMomenta D (j+1) α p := by
    refine ⟨fun i => (hp i).le, ?_⟩
    rw [hcons]
    exact ⟨0, 0, by ext <;> simp⟩
  rw [criticalF54_trim_symbol_eq_sub_adapted D (j+1) hKN hκK hρK hs htrim n α p hPhys,
    localize_normalized_readout, JetKernel.symbol_normalize, JetKernel.symbol_normalize,
    ← mul_sub]
  change HasSum _ (ζ⁻¹ ^ ((n+2)/2) * (P - V))
  rw [hLocal.tsum_eq] at hPlane
  convert hPlane using 1
  rw [← mul_sub, mul_left_comm (c (n+2)), ← mul_assoc (c (n+2)), mul_inv_cancel₀ (hc n), one_mul]

end TiltedIsing.Impl.Reference.Packet7R1
