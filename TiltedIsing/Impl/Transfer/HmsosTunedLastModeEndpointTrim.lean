-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54MatchedFlow
public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
import TiltedIsing.Impl.RG.CoefficientSplitting
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkNorm
import TiltedIsing.Impl.RG.JetKernelEndpointWeight
import TiltedIsing.Impl.RG.JetKernelTrimAdd
import TiltedIsing.Impl.RG.JetKernelTrimLocal
import Mathlib.Tactic

/-! # Reading the initial sampled trim at the matched endpoint rate -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers
open scoped Classical ENNReal

/-- Retain the coefficients in which every external leg has derivative order zero. -/
private noncomputable def zeroJetPart {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) : JetKernel p where
  value n a x := if ∀ i, (a i).2 = JetMultiIndex.zero then V.value n a x else 0
  antisymmetric n a x π := by
    have he : (∀ i, (a (π i)).2 = JetMultiIndex.zero) ↔ ∀ i, (a i).2 = JetMultiIndex.zero := by
      constructor
      · intro h i
        simpa only [Equiv.apply_symm_apply] using h (π.symm i)
      · exact fun h i => h (π i)
    simp only [Function.comp_apply, he]
    split_ifs <;> simp [V.antisymmetric]
  support n a h x := by
    split_ifs <;> simp [V.support n a h x]
  translate n a x z := by
    split_ifs <;> simp [V.translate]

private theorem zeroJetPart_initialMomentMass {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (κ s : ℝ) (n : ℕ) :
    (zeroJetPart V).initialMomentMass κ s n =
      ∑ α : Fin (n + 2) → Fin 4, ∑' z : RGAnchoredPositionTuple (n + 1),
        ENNReal.ofReal (‖coefficientRgJetKernelOrdered V (n + 2) α z.val‖ *
          jetInitialMomentWeight κ s z.val) := by
  unfold JetKernel.initialMomentMass
  rw [tsum_fintype]
  have he (a : Fin (n + 2) → JetLeg) :
      (∑' z : RGAnchoredPositionTuple (n + 1), ‖(zeroJetPart V).value (n + 2) a z.val‖ₑ *
        ENNReal.ofReal (s ^ jetWordOrder a * jetInitialMomentWeight κ s z.val)) =
      if (∀ i, (a i).2 = JetMultiIndex.zero) then
        ∑' z : RGAnchoredPositionTuple (n + 1),
          ENNReal.ofReal (‖coefficientRgJetKernelOrdered V (n + 2) (fun i => (a i).1) z.val‖ *
            jetInitialMomentWeight κ s z.val) else 0 := by
    by_cases ha : ∀ i, (a i).2 = JetMultiIndex.zero
    · have ho : jetWordOrder a = 0 := by
        simp [jetWordOrder, ha, JetMultiIndex.order, JetMultiIndex.zero]
      have hword : (fun i => ((a i).1, JetMultiIndex.zero)) = a :=
        funext fun i => Prod.ext rfl (ha i).symm
      simp [zeroJetPart, coefficientRgJetKernelOrdered, hword, ha, ho, ENNReal.ofReal_mul, ← ofReal_norm]
    · simp [zeroJetPart, ha]
  simp_rw [he]
  exact jetWord_sum_prescribed_derivatives (M := ENNReal) (n + 2) (fun _ => JetMultiIndex.zero)
    (fun α => ∑' z : RGAnchoredPositionTuple (n + 1),
      ENNReal.ofReal (‖coefficientRgJetKernelOrdered V (n + 2) α z.val‖ *
        jetInitialMomentWeight κ s z.val))

private theorem zeroJetPart_initialMomentNorm_le_halfEndpoint
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (ε : ConditionalRGDegreeParameter) (t κ₀ : {x : ℝ // 0 < x})
    (κ ρ : ℝ) (hρ : 0 ≤ ρ)
    (hκ₀ : Real.sqrt 2 * κ ≤ κ₀.val) (hρε : Real.sqrt 2 * ρ ≤ ε.val⁻¹) :
    (zeroJetPart V).initialMomentNorm κ ρ (2 * t.val) ≤
      conditionalRGInfraredEndpointNorm ε t κ₀ (coefficientRgJetKernelOrdered V) := by
  have ht : 0 < t.val := t.property
  have hroot : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hpower (n : ℕ) :
      ρ ^ (n + 2) * (2 * t.val) ^ ((n + 2 : ℝ) / 2 - 2) =
        (Real.sqrt 2 * ρ) ^ (n + 2) * t.val ^ ((n + 2 : ℝ) / 2 - 2) / 4 := by
    have he : (2 : ℝ) ^ ((n + 2 : ℝ) / 2 - 2) = (Real.sqrt 2) ^ (n + 2) / 4 := by
      rw [Real.rpow_sub (by norm_num : 0 < (2 : ℝ))]
      rw [show (n + 2 : ℝ) / 2 = (1 / 2 : ℝ) * (n + 2 : ℝ) by ring,
        Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), ← Real.sqrt_eq_rpow]
      rw [show (n + 2 : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      norm_num
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) ht.le,
      he, mul_pow]
    ring
  have hweight {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ × ℤ) :
      jetInitialMomentWeight κ (2 * t.val) x ≤
        4 * ((1 + t.val * conditionalRGTupleDiameter x) ^ 2 *
          Real.exp (2 * κ₀.val * conditionalRGPositionTreeLength t.val x)) := by
    have hd := jetPositionDiameter_le_sourceDiameter hn x
    have hdiam : 0 ≤ t.val * (jetPositionDiameter x : ℝ) :=
      mul_nonneg ht.le (NNReal.coe_nonneg _)
    have hfactor : 1 + 2 * t.val * (jetPositionDiameter x : ℝ) ≤
        2 * (1 + t.val * conditionalRGTupleDiameter x) := by
      linarith only [mul_le_mul_of_nonneg_left hd ht.le]
    have hsq := pow_le_pow_left₀ (by linarith only [hdiam] :
      0 ≤ 1 + 2 * t.val * (jetPositionDiameter x : ℝ)) hfactor 2
    have he : jetPositionWeight κ (2 * t.val) x ≤
        jetPositionWeight κ₀.val t.val x := by
      have hm : Real.sqrt ((2 * t.val) * (jetPositionDiameter x : ℝ)) =
          Real.sqrt 2 * Real.sqrt (t.val * (jetPositionDiameter x : ℝ)) := by
        rw [mul_assoc, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
      unfold jetPositionWeight
      rw [hm, ← mul_assoc, mul_comm κ (Real.sqrt 2)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ₀ (Real.sqrt_nonneg _))
    have htree := he.trans (jetPositionWeight_le_sourceTreeWeight hn κ₀.val t.val κ₀.property.le ht.le x)
    unfold jetInitialMomentWeight
    refine (mul_le_mul hsq htree (Real.exp_pos _).le (sq_nonneg _)).trans_eq ?_
    ring
  unfold JetKernel.initialMomentNorm conditionalRGInfraredEndpointNorm
  simp only [Real.rpow_eq_pow]
  refine ENNReal.summable.tsum_le_tsum_of_inj (fun n : ℕ => n + 2)
    (by intro a b h; dsimp at h; omega) (fun _ _ => bot_le) ?_ ENNReal.summable
  intro n
  by_cases hn : Even (n + 2)
  · rw [dite_eq_left ⟨by omega, hn⟩, hpower]
    let mass (α : Fin (n + 2) → Fin 4) (x : Fin (n + 2) → ℤ × ℤ) :=
      ENNReal.ofReal (‖coefficientRgJetKernelOrdered V (n + 2) α x‖ *
        (1 + t.val * conditionalRGTupleDiameter x) ^ 2 *
        Real.exp (2 * κ₀.val * conditionalRGPositionTreeLength t.val x))
    have hm : (zeroJetPart V).initialMomentMass κ (2 * t.val) n ≤
        4 * ⨆ root : ℤ × ℤ, ∑' α : Fin (n + 2) → Fin 4,
          ∑' x : Fin (n + 2) → ℤ × ℤ, if x ⟨0, by omega⟩ = root then mass α x else 0 := by
      apply le_trans _ (mul_le_mul_right (le_iSup _ (0 : ℤ × ℤ)) _)
      rw [zeroJetPart_initialMomentMass, ← ENNReal.tsum_mul_left, tsum_fintype]
      apply Finset.sum_le_sum
      intro α _
      have hsub := tsum_subtype {x : Fin (n + 2) → ℤ × ℤ | x ⟨0, by omega⟩ = 0} (mass α)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq] at hsub
      rw [← hsub, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro z
      have hh := mul_le_mul_of_nonneg_left (hweight (by omega : 0 < n + 2) z.val)
        (norm_nonneg (coefficientRgJetKernelOrdered V (n + 2) α z.val))
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      apply ENNReal.ofReal_le_ofReal
      refine hh.trans_eq ?_
      ring
    have hdeg : (Real.sqrt 2 * ρ) ^ (n + 2) ≤ ε.val ^ (-((n + 2 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg ε.property.1.le, Real.rpow_natCast]
      simpa only [inv_pow] using pow_le_pow_left₀ (mul_nonneg hroot hρ) hρε (n + 2)
    have hf : (Nat.factorial (n + 1) : ENNReal)⁻¹ =
        ENNReal.ofReal ((Nat.factorial (n + 1) : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    refine (mul_le_mul_right (mul_le_mul_right hm _) _).trans ?_
    change _ ≤ ENNReal.ofReal _ * (⨆ root : ℤ × ℤ, ∑' α, ∑' x,
      if x ⟨0, by omega⟩ = root then mass α x else 0)
    rw [hf, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    simp only [show n + 2 - 1 = n + 1 from by omega, div_eq_mul_inv]
    norm_num only [Nat.cast_add, Nat.cast_ofNat] at hdeg ⊢
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdeg
      (Real.rpow_nonneg ht.le _)) (by positivity : 0 ≤ ((n + 1).factorial : ℝ)⁻¹) using 1; ring
  · rw [dite_eq_right (fun h => hn h.2)]
    have hz (α : Fin (n + 2) → Fin 4) (z : RGAnchoredPositionTuple (n + 1)) :
        coefficientRgJetKernelOrdered V (n + 2) α z.val = 0 :=
      V.support _ _ (fun h => hn h.2.1) _
    simp [zeroJetPart_initialMomentMass, hz]

private theorem onsite_value_eq_zero_of_jet_mismatch
    {p : Fin 2 → ℝ × ℝ} {d n : ℕ} (hd : 2 ≤ d) (he : Even d)
    (b : Fin d → JetLeg) (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (c : ℂ) (a : Fin n → JetLeg) (x : Fin n → HexCoord)
    (h : ¬ ((∀ i, (a i).2 = JetMultiIndex.zero) ↔ ∀ i, (b i).2 = JetMultiIndex.zero)) :
    (JetKernel.onsite p d hd he b hb hm c).value n a x = 0 := by
  by_cases hn : n = d
  · subst n
    have hz : jetWordDelta b a = 0 := by
      by_contra hne
      obtain ⟨π, hπ⟩ := jetWordDelta_nonzero b a hne
      apply h
      rw [← hπ]
      exact π.surjective.forall
    simp [JetKernel.onsite, hz]
  · simp [JetKernel.onsite, hn]

private theorem compensated_eq_zeroJetPart_add_slope
    (W : RenormalizedQuasiparticleInteraction) (s : ℝ) (l : JetLocalCoefficients) :
    let V := W.toJetKernel.add (JetKernel.localize W.fermiPoint s l)
    V = (zeroJetPart V).add (JetKernel.localize W.fermiPoint s ⟨0, l.slope, 0⟩) := by
  intro V
  apply JetKernel.ext_value
  funext n a x
  have hZeroQuadratic (w : Fin 2) :
      ∀ i, (jetQuadraticWord w JetMultiIndex.zero i).2 = JetMultiIndex.zero := by
    intro i
    fin_cases i <;> simp [jetQuadraticWord]
  have hSlopeWord (w e : Fin 2) :
      ¬ ∀ i, (jetQuadraticWord w (JetMultiIndex.unit e) i).2 = JetMultiIndex.zero := by
    intro h
    have hunit : JetMultiIndex.unit e = JetMultiIndex.zero := by
      simpa [jetQuadraticWord] using h 1
    have he := congrArg (fun m : JetMultiIndex => m.val e) hunit
    simp [JetMultiIndex.unit, JetMultiIndex.zero] at he
  have hSlope (w e : Fin 2) (hzero : ∀ i, (a i).2 = JetMultiIndex.zero) :
      (jetLocalQuadratic W.fermiPoint w (JetMultiIndex.unit e)
        (Complex.I * l.slope w e)).value n a x = 0 :=
    onsite_value_eq_zero_of_jet_mismatch _ _ _ _ _ _ _ _
      (fun h => hSlopeWord w e (h.mp hzero))
  have hMass (w : Fin 2) (hzero : ¬ ∀ i, (a i).2 = JetMultiIndex.zero) :
      (jetLocalQuadratic W.fermiPoint w JetMultiIndex.zero
        ((s : ℂ) * l.nu w)).value n a x = 0 :=
    onsite_value_eq_zero_of_jet_mismatch _ _ _ _ _ _ _ _
      (fun h => hzero (h.mpr (hZeroQuadratic w)))
  have hQuartic (hzero : ¬ ∀ i, (a i).2 = JetMultiIndex.zero) :
      (jetLocalQuartic W.fermiPoint l.quartic).value n a x = 0 :=
    onsite_value_eq_zero_of_jet_mismatch (b := jetQuarticWord) _ _ _ _ _ _ _
      (fun h => hzero (h.mpr (fun _ => rfl)))
  have hqzero (w : Fin 2) :
      (jetLocalQuadratic W.fermiPoint w JetMultiIndex.zero 0).value n a x = 0 := by
    simp [jetLocalQuadratic, JetKernel.onsite]
  have hquarticzero : (jetLocalQuartic W.fermiPoint 0).value n a x = 0 := by
    simp [jetLocalQuartic, JetKernel.onsite]
  change V.value n a x = _ + _
  by_cases ha : ∀ i, (a i).2 = JetMultiIndex.zero
  · simp [zeroJetPart, ha, JetKernel.localize, JetKernel.add, JetKernel.finSum,
      hSlope, hqzero, hquarticzero]
  · have hW : W.toJetKernel.value n a x = 0 := W.toJetKernel_derivative n a
      (not_forall.mp ha) x
    simp [V, zeroJetPart, ha, JetKernel.localize, JetKernel.add, JetKernel.finSum,
      hW, hMass, hQuartic, hqzero, hquarticzero]

set_option backward.isDefEq.respectTransparency false in
/-- Apply the half-chart endpoint budget of the actual compensated member
to its two outer-chart trims. The doubled scale is paid by the
displayed spatial and degree reserves. The degree-factor gain cancels the
loss from the two diameter moments. The local slope has zero trim, so the
ordered endpoint budget suffices (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_sampledCompensatedInitialTrims_of_halfEndpointBudget :
    ∃ cS c : ℝ, 1 ≤ cS ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData) (W : RenormalizedQuasiparticleInteraction)
        (l : JetLocalCoefficients) (ε : ConditionalRGDegreeParameter) (κ₀ : {x : ℝ // 0 < x})
        (κ ρ ρvac δ : ℝ), 0 < κ → κ ≤ c → 0 < ρ → ρ ≤ ρvac →
        Real.sqrt 2 * κ ≤ κ₀.val → Real.sqrt 2 * ρvac ≤ ε.val⁻¹ →
        letI := lastMode_commonF54SamplingKernel
        let s := infraredScale D.shell 0
        let t := (criticalHalfCutoff D).shell.dStar
        let V := W.toJetKernel.add (JetKernel.localize W.fermiPoint s l)
        conditionalRGInfraredEndpointNorm ε t κ₀ (coefficientRgJetKernelOrdered V) ≤
          ENNReal.ofReal δ →
        V.FiniteAt κ ρ s ∧
          (V.trim D.shell 0).normAt κ ρ s ≤ ENNReal.ofReal (3 * cS * δ) ∧
          (V.trim D.shell 0).normAt κ ρvac s ≤ ENNReal.ofReal (3 * cS * δ) := by
  let _ := lastMode_commonF54SamplingKernel
  obtain ⟨cS, c, hcS, hc, htrim⟩ := JetKernel.trim_initialMomentNorm_le
  refine ⟨cS, c, hcS, hc, ?_⟩
  intro D W l ε κ₀ κ ρ ρvac δ hκ hκc hρ hρvac hκ₀ hρε s t V hV
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hscale : 2 * t.val = s := by
    change 2 * (D.shell.dStar.val / 2) = D.shell.dStar.val / (2 : ℝ) ^ (0 : ℕ)
    ring
  have hd : JetSamplingKernel.Valid D.shell 0 :=
    (lastMode_commonF54SamplingKernel_eq_on_chart D 0).2.2.mpr (jetF54SamplingKernel_valid D 0)
  let L := JetKernel.localize W.fermiPoint s ⟨0, l.slope, 0⟩
  have hv : V = (zeroJetPart V).add L := compensated_eq_zeroJetPart_add_slope W s l
  have hbound (r : ℝ) (hr : 0 < r) (hrvac : r ≤ ρvac) :
      V.FiniteAt κ r s ∧ (V.trim D.shell 0).normAt κ r s ≤ ENNReal.ofReal (3 * cS * δ) := by
    have hdeg : Real.sqrt 2 * r ≤ ε.val⁻¹ :=
      (mul_le_mul_of_nonneg_left hrvac (Real.sqrt_nonneg _)).trans hρε
    have hmoment : (zeroJetPart V).initialMomentNorm κ r s ≤ ENNReal.ofReal δ :=
      (hscale ▸ zeroJetPart_initialMomentNorm_le_halfEndpoint V ε t κ₀ κ r hr.le
        hκ₀ hdeg).trans hV
    have hfin : (zeroJetPart V).FiniteAt κ r s :=
      ((normAt_le_initialMomentNorm (zeroJetPart V) κ r s hs.le).trans hmoment).trans_lt
        ENNReal.ofReal_lt_top
    have hL : L.FiniteAt κ r s := JetKernel.localize_finiteAt _ _ _ _ _
    have he : V.trim D.shell 0 = (zeroJetPart V).trim D.shell 0 := by
      refine (congrArg (fun K : JetKernel W.fermiPoint => K.trim D.shell 0) hv).trans ?_
      rw [JetKernel.trim_add_of_finiteAt hfin hL hκ hr hs D.shell 0 hd,
        show L.trim D.shell 0 = JetKernel.zero W.fermiPoint from JetKernel.trim_localize ..]
      apply JetKernel.ext_value
      funext n a x
      exact add_zero (zeroJetPart V |>.trim D.shell 0 |>.value n a x)
    refine ⟨hv ▸ hfin.add hL hs.le, ?_⟩
    rw [he]
    refine (htrim κ hκ.le hκc D.shell 0 hd r W.fermiPoint (zeroJetPart V)).trans ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * cS)]
    exact mul_le_mul_right hmoment _
  exact ⟨(hbound ρ hρ hρvac).1, (hbound ρ hρ hρvac).2,
    (hbound ρvac (hρ.trans_le hρvac) le_rfl).2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Both initial trims on the compensated interaction of a matched member
use its endpoint budget. The native tuned rate dominates the member's own
rate. The comparison requires the displayed spatial and degree reserves at
the matched parameters (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_sampledMatchedInitialTrims_of_endpointReserves :
    ∃ cS c : ℝ, 1 ≤ cS ∧ 0 < c ∧
      ∀ [LinearOrder FieldOccurrence]
        {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hb : β ∈ F.betaRange}
        {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
        {w : LiquidHoneycombWeights} {D : AdaptedInfraredCutoffData}
        (MP : CoefficientRgMatchedFlowParameters)
        (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ)
        (_sites : ℕ ≃ HexCoord) (C₀ c₀ κ ρ ρvac : ℝ),
        O.IsMatchedFlowMember MP F β hb ξ hξ w →
        0 ≤ β → 0 < κ → κ ≤ c → 0 < ρ → ρ ≤ ρvac →
        Real.sqrt 2 * κ ≤ MP.κ → Real.sqrt 2 * ρvac ≤ MP.ε⁻¹ →
        letI := lastMode_commonF54SamplingKernel
        let s := infraredScale D.shell 0
        let δ := coefficientRgMovingScale (max C₀ MP.Cd) (min c₀ MP.cd) β
        let V := O.initialInteraction
        V.FiniteAt κ ρ s ∧
          (V.trim D.shell 0).normAt κ ρ s ≤ ENNReal.ofReal (3 * cS * δ) ∧
          (V.trim D.shell 0).normAt κ ρvac s ≤ ENNReal.ofReal (3 * cS * δ) := by
  obtain ⟨cS, c, hcS, hc, htrim⟩ := lastMode_sampledCompensatedInitialTrims_of_halfEndpointBudget
  refine ⟨cS, c, hcS, hc, ?_⟩
  intro order F β hb ξ hξ w D MP O sites C₀ c₀ κ ρ ρvac
    hmember hβ hκ hκc hρ hρvac hκ₀ hρε s δ V
  obtain ⟨hBeta, _, hCd, hcd, hε, hδ, hend, _, _, _, _, _, _, Cf, Kf, htie⟩ := hmember
  obtain ⟨ε, κ₀, he, hk, hBudget⟩ := hend
  obtain ⟨_, _, _, _, L, packing, y, _, _, _, _, _, _, hscale, _, _, _, _, _, hsep, htied⟩ := htie
  obtain ⟨Q⟩ := propFermionInputCoefficientSplitting F β hb ξ hξ
  obtain ⟨hAnchor, hinitial⟩ := htied Q sites
  let W := movingFirstStepPhysicalInteraction Q L packing Kf y sites MP.a MP.c MP.r
    D.shell.p hsep hAnchor
  have hOuter : s = MP.s₀.val := by simpa [s, infraredScale] using hscale
  have hV : V = W.toJetKernel.add (JetKernel.localize D.shell.p s (coefficientRgCompensatingJet y.val)) := by
    rw [hOuter]
    exact hinitial
  have hRate : O.dBeta ≤ δ := by
    rw [O.dBeta_eq, hBeta, hCd, hcd]
    unfold δ coefficientRgMovingScale
    exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right _ _)) (Real.rpow_nonneg hβ _)))
      (Real.exp_pos _).le (MP.Cd_pos.le.trans (le_max_right _ _))
  have hδ' := hBudget.trans (ENNReal.ofReal_le_ofReal (hδ.trans hRate))
  have hκ₀' : Real.sqrt 2 * κ ≤ κ₀.val := by rwa [hk]
  have hρε' : Real.sqrt 2 * ρvac ≤ ε.val⁻¹ := by rwa [he, hε]
  change conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff D).shell.dStar κ₀
    (coefficientRgJetKernelOrdered V) ≤ ENNReal.ofReal δ at hδ'
  rw [hV] at hδ' ⊢
  exact htrim D W (coefficientRgCompensatingJet y.val) ε κ₀ κ ρ ρvac δ
    hκ hκc hρ hρvac hκ₀' hρε' hδ'

end TiltedIsing.Impl.Transfer
