-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteCanonicalTwoLeg
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteCoefficientSymbol
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuadraticSeed
import TiltedIsing.Impl.RG.JetKernelSymbolLowCongruence
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import TiltedIsing.Impl.RG.JetKernelOneStepWickClassSeries
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutLinearity
import Mathlib.Tactic

/-! # Prepared shell-one plaquette transport on the receiver plateau -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem int_eq_zero_of_abs_mul_pi_lt (k : ℤ)
    (hk : |(k : ℝ) * Real.pi| < Real.pi) : k = 0 := by
  rw [abs_mul, abs_of_pos Real.pi_pos] at hk
  have hab : |(k : ℝ)| < 1 := by
    have H := (lt_div_iff₀ Real.pi_pos).mpr hk
    simpa only [div_self Real.pi_ne_zero] using H
  have h := abs_lt.mp hab
  have h₁ : -1 < k := by exact_mod_cast h.1
  have h₂ : k < 1 := by exact_mod_cast h.2
  omega

private theorem cell_balanced_quadratic_blackFirst (R : ℝ) (hR : R < Real.pi / 2)
    (w v : Fin 2) (q : Fin 2 → Momentum)
    (hq : JetPhysicalCarrier chartCellFermi R ![jetBlackLabel w, jetWhiteLabel v] q) :
    w = v ∧ q 0 = q 1 := by
  let k : ℤ := (w.val : ℤ) - v.val
  have hF (w : Fin 2) : chartCellFermi w = ((w.val : ℝ) * Real.pi, (w.val : ℝ) * Real.pi) := by
    fin_cases w <;> simp [chartCellFermi, Prod.zero_eq_mk]
  have hB (w : Fin 2) (p : Momentum) :
      infraredSignedMomentum (jetBlackLabel w) (chartCellFermi
        (infraredLabelFlavor (jetBlackLabel w)) + p) = chartCellFermi w + p := by
    fin_cases w <;> rfl
  have hW (v : Fin 2) (p : Momentum) :
      infraredSignedMomentum (jetWhiteLabel v) (chartCellFermi
        (infraredLabelFlavor (jetWhiteLabel v)) + p) = -(chartCellFermi v + p) := by
    fin_cases v <;> simp [jetWhiteLabel, infraredSignedMomentum, infraredLabelFlavor]
  obtain ⟨m, n, hmn⟩ := hq.2
  simp only [Fin.sum_univ_two, infraredPhysicalMomenta, Matrix.cons_val_zero, Matrix.cons_val_one,
    hB, hW] at hmn
  simp only [hF] at hmn
  have h₀ := (coord_le_momentumNorm (q 0))
  have h₁ := (coord_le_momentumNorm (q 1))
  have hm₀ := congrArg Prod.fst hmn
  have hn₀ := congrArg Prod.snd hmn
  simp only [Prod.fst_add, Prod.fst_neg] at hm₀
  simp only [Prod.snd_add, Prod.snd_neg] at hn₀
  have hm : 2 * m - k = 0 := by
    apply int_eq_zero_of_abs_mul_pi_lt
    have h : ((2 * m - k : ℤ) : ℝ) * Real.pi = (q 0).1 - (q 1).1 := by
      push_cast [k]
      linear_combination -hm₀
    rw [h]
    exact (abs_sub _ _).trans_lt (by linarith [h₀.1.trans (hq.1 0), h₁.1.trans (hq.1 1)])
  have hn : 2 * n - k = 0 := by
    apply int_eq_zero_of_abs_mul_pi_lt
    have h : ((2 * n - k : ℤ) : ℝ) * Real.pi = (q 0).2 - (q 1).2 := by
      push_cast [k]
      linear_combination -hn₀
    rw [h]
    exact (abs_sub _ _).trans_lt (by linarith [h₀.2.trans (hq.1 0), h₁.2.trans (hq.1 1)])
  have hk : -2 < k ∧ k < 2 := by dsimp only [k]; omega
  have he : w = v := Fin.ext (by dsimp only [k] at hm; omega)
  have hk0 : k = 0 := by simp [k, he]
  have hm' : m = 0 := by omega
  have hn' : n = 0 := by omega
  rw [he, hm'] at hm₀
  rw [he, hn'] at hn₀
  refine ⟨he, Prod.ext ?_ ?_⟩
  · linear_combination hm₀
  · linear_combination hn₀

private theorem cell_balanced_quadratic_labels (α : Fin 2 → Fin 4)
    (h : InfraredBalancedLabels α) :
    (∃ w v : Fin 2, α = ![jetBlackLabel w, jetWhiteLabel v]) ∨
      (∃ w v : Fin 2, α = ![jetBlackLabel w, jetWhiteLabel v] ∘ Equiv.swap 0 1) := by
  have hα : α = ![α 0, α 1] := by funext i; fin_cases i <;> rfl
  have hc : (α 0).val % 2 ≠ (α 1).val % 2 :=
    infraredBalancedLabels_quadratic _ _ (hα ▸ h)
  have H : ∀ a b : Fin 4, a.val % 2 ≠ b.val % 2 →
      (∃ w v : Fin 2, ![a,b] = ![jetBlackLabel w, jetWhiteLabel v]) ∨
        (∃ w v : Fin 2, ![a,b] = ![jetBlackLabel w, jetWhiteLabel v] ∘ Equiv.swap 0 1) := by decide
  rw [hα]
  exact H _ _ hc

private theorem quadratic_symbolEquivalent_of_diagonal (D : InfraredShellData)
    (K J : JetKernel chartCellFermi)
    (hK : ∀ n, n ≠ 2 → ∀ a x, K.value n a x = 0)
    (hJ : ∀ n, n ≠ 2 → ∀ a x, J.value n a x = 0)
    (h : ∀ (w : Fin 2) (q : Momentum), momentumNorm q ≤ chartCellSamplingRadius D 1 →
      K.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
      J.symbol 1 (jetQuadraticLabels w) (fun _ => q)) :
    K.SymbolEquivalent (chartCellSamplingRadius D 1) J := by
  intro n α q hq
  by_cases hn : n = 1
  swap
  · have he : n + 1 ≠ 2 := by omega
    simp [JetKernel.symbol, hK _ he, hJ _ he]
  subst n
  by_cases hb : InfraredBalancedLabels α
  swap
  · exact (K.symbol_eq_zero_of_not_supported 1 α q (fun h => hb h.2.2)).trans
      (J.symbol_eq_zero_of_not_supported 1 α q (fun h => hb h.2.2)).symm
  let R := chartCellSamplingRadius D 1
  rcases cell_balanced_quadratic_labels α hb with ⟨w,v,rfl⟩ | ⟨w,v,rfl⟩
  · obtain ⟨rfl, hq'⟩ := cell_balanced_quadratic_blackFirst R (chartCellSamplingRadius_lt D 1) w v q hq
    have he : q = fun _ => q 0 := by funext i; fin_cases i <;> simp [← hq']
    rw [he]
    exact h w _ (hq.1 0)
  · let π := Equiv.swap (0 : Fin 2) 1
    let b : Fin 2 → Fin 4 := ![jetBlackLabel w, jetWhiteLabel v]
    let p := q ∘ π
    have hπ (i : Fin 2) : π (π i) = i := Equiv.swap_apply_self _ _ i
    have hp : JetPhysicalCarrier chartCellFermi R b p := by
      refine ⟨fun i => hq.1 (π i), ?_⟩
      have he (i : Fin 2) :
          infraredPhysicalMomenta chartCellFermi b p i =
          infraredPhysicalMomenta chartCellFermi (b ∘ π) q (π i) := by
        simp [infraredPhysicalMomenta, p, hπ]
      simp_rw [he]
      rw [Equiv.sum_comp]
      exact hq.2
    obtain ⟨rfl, hq'⟩ := cell_balanced_quadratic_blackFirst R (chartCellSamplingRadius_lt D 1) w v p hp
    have he : p = fun _ => p 0 := by funext i; fin_cases i <;> simp [← hq']
    have hpq : p ∘ π = q := by funext i; simp [p, hπ]
    have hphysical : JetPhysicalCarrier chartCellFermi R (jetQuadraticLabels w) p := hp
    have hm' := hphysical.2
    rw [jetPhysicalMomentum_sum] at hm'
    change K.symbol 1 (jetQuadraticLabels w ∘ π) q = J.symbol 1 (jetQuadraticLabels w ∘ π) q
    rw [← hpq, K.symbol_permute 1 _ p hm' π, J.symbol_permute 1 _ p hm' π, he, h w _ (hp.1 0)]

private theorem plaquetteOnePair_other_degree (D : InfraredShellData) (a z : ℝ)
    (i : PrintedPreparedPlaquetteOnePair) (n : ℕ) (hn : n ≠ 2)
    (α : Fin n → JetLeg) (x : Fin n → Position) :
    (((printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))).normalize
      (1 + (z : ℂ))).value n α x = 0 := by
  let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair
    (fun _ : Fin 1 => (0, 0))
  have h := jetCanonicalSelf_value_eq_zero_of_ne g i.val (printedPreparedBareTerm a .plaquette)
    n α x (fun h => hn (h.trans (plaquetteOnePair_degrees i).2))
  change ((1 + (z : ℂ))⁻¹) ^ (n / 2) *
    (JetKernel.oneStepCanonicalSelf g i.val (printedPreparedBareTerm a .plaquette)).value n α x = 0
  rw [h, mul_zero]

private theorem finSum_lowForm_of_finiteAt {I : Type*} [Fintype I]
    (K : I → JetKernel chartCellFermi) {κ b s R : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s) (hK : ∀ i, (K i).FiniteAt κ b s)
    (φ : JetLowFamily R 2) (hφ : φ.SummableFirst) :
    (JetKernel.finSum K).lowForm 0 φ = ∑ i, (K i).lowForm 0 φ := by
  have he : JetKernel.finSum K = JetKernel.tsum K := by
    apply JetKernel.ext_value
    funext n a x
    change (∑ i, (K i).value n a x) = ∑' i, (K i).value n a x
    rw [tsum_fintype]
  have hn : (∑' i, (K i).normAt κ b s) < ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun i _ => hK i)
  rw [he, JetKernel.lowForm_tsum_of_norms K hκ hb hs hn 0 φ hφ, tsum_fintype]

/-- The signed quadratic plaquette fibre at the first receiving shell
has the same normalized packet sum as the printed prepared occurrence.
The shell-one interval and ratio bound are the seed's own norm domain. -/
theorem printedPreparedShellOnePlaquetteFibre_quadratic_transport
    (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → |z| ≤ 1 / 96 → ∀ (q : Probe 1 2),
      let S := printedPreparedShellOneSeed D a z
      let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
      let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
      HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
        (S.term i.val).lowForm 0 (preparedParentCellProbe D q))
        (printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
          ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
            (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 0 γ)) := by
  obtain ⟨r₀, hr₀, hiff⟩ := printedPreparedShellOnePlaquetteFibre_quadratic_transport_iff D
  obtain ⟨capA, b, hcapA, hb, hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨capJ, hcapJ, hstencil⟩ := preparedParentPrintedQuadraticStencil_finiteAt
  let κ := min capA capJ
  have hκ : 0 < κ := lt_min hcapA hcapJ
  obtain ⟨A, r₁, _, hr₁, hseed⟩ := hseed κ b hκ (min_le_left _ _) le_rfl
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro a z ha hz q S τ past
  let t := infraredScale D 1
  let s := infraredScale D 0
  let φ := preparedParentCellProbe D q
  let K (i : PrintedPreparedPlaquetteOnePair) :=
    ((printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))).normalize (1 + (z : ℂ))
  let J (i : PrintedPreparedPlaquetteOnePair) :=
    preparedParentPrintedQuadraticStencil D 1 (fun w => (t : ℂ) * ((K i).localReadout t).nu w)
      ((K i).localReadout t).slope
  let U := printedPreparedPlaquetteRawQuadratic D a z
  let L := JetKernel.finSum J
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hK (i : PrintedPreparedPlaquetteOnePair) : (K i).FiniteAt κ b t := by
    have hN := (hseed a z (ha.trans_le (min_le_right _ _)) hz).1 (.inr (.inl (i.val, .plaquette)))
    have hKn : wickJoinedNormAt (K i) κ b t ≤ (wickJoinedReweight (K i) κ s).pretrimNorm κ b s := by
      rw [show t = s / 2 from infraredScale_succ D 0]
      exact wickJoinedNormAt_half_le_reweight_pretrim (K i) κ b s hκ.le hs
    exact (wickNormAt_le_joinedNormAt (K i) κ b t hκ.le ht.le).trans_lt (hKn.trans_lt hN)
  have hJ (i : PrintedPreparedPlaquetteOnePair) : (J i).FiniteAt κ b t :=
    hstencil D 1 κ b hκ.le (min_le_right _ _) _ _
  have hU : U.FiniteAt κ b t := (JetKernel.finSum_normAt_le K κ b t ht.le).trans_lt
    (ENNReal.sum_lt_top.mpr (fun i _ => hK i))
  have hL : L.FiniteAt κ b t := (JetKernel.finSum_normAt_le J κ b t ht.le).trans_lt
    (ENNReal.sum_lt_top.mpr (fun i _ => hJ i))
  have hUz (n : ℕ) (hn : n ≠ 2) (a' : Fin n → JetLeg) (x : Fin n → Position) :
      U.value n a' x = 0 := by
    change (∑ i, (K i).value n a' x) = 0
    exact Finset.sum_eq_zero fun i _ => plaquetteOnePair_other_degree D a z i n hn a' x
  have hLz (n : ℕ) (hn : n ≠ 2) (a' : Fin n → JetLeg) (x : Fin n → Position) :
      L.value n a' x = 0 := by
    change (∑ i, (J i).value n a' x) = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    dsimp only [J, preparedParentPrintedQuadraticStencil]
    exact preparedParentQuadraticRow_value_of_ne_two _ n hn a' x
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hread := jetPropagatorMark_readout_finSum K (fun _ => 1) κ b t t hκ hb' ht hK
  simp only [JetKernel.oneStep_smul_one, one_smul] at hread
  change jetFlowLocalEncode (U.localReadout t) = _ at hread
  have hν (w : Fin 2) : (U.localReadout t).nu w = ∑ i, ((K i).localReadout t).nu w := by
    have H := congrArg (fun x => x.1 w) hread
    simpa [jetFlowLocalEncode, Prod.fst_sum, Finset.sum_apply] using H
  have hv (w e : Fin 2) : (U.localReadout t).slope w e = ∑ i, ((K i).localReadout t).slope w e := by
    have H := congrArg (fun x => x.2.1 w e) hread
    simpa [jetFlowLocalEncode, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using H
  have hbox (w : Fin 2) (p : Momentum) (hp : momentumNorm p ≤ chartCellSamplingRadius D 1) :
      U.symbol 1 (jetQuadraticLabels w) (fun _ => p) = L.symbol 1 (jetQuadraticLabels w) (fun _ => p) := by
    have hsum := jetPropagatorMark_symbol_finSum J (fun _ => 1) κ b t hκ.le hb' ht hJ 0
      (jetQuadraticLabels w) (fun _ => p)
    simp only [JetKernel.oneStep_smul_one, one_mul] at hsum
    have hUread := printedPreparedPlaquette_rawQuadratic_symbol_eq_stencil D a z w p
    change U.symbol 1 (jetQuadraticLabels w) (fun _ => p) =
      (preparedParentPrintedQuadraticStencil D 1 (fun w => (t : ℂ) * (U.localReadout t).nu w)
        (U.localReadout t).slope).symbol 1 (jetQuadraticLabels w) (fun _ => p) at hUread
    have hLread : (L.symbol 1 (jetQuadraticLabels w) (fun _ => p)) =
        ∑ i, (J i).symbol 1 (jetQuadraticLabels w) (fun _ => p) := hsum
    have hJs (i : PrintedPreparedPlaquetteOnePair) :
        (J i).symbol 1 (jetQuadraticLabels w) (fun _ => p) =
          preparedParentPrintedQuadraticLocal ((t : ℂ) * ((K i).localReadout t).nu w)
            (((K i).localReadout t).slope w 0) (((K i).localReadout t).slope w 1) p := by
      exact preparedParentPrintedQuadraticStencil_symbol D 1 _ _ w p hp
    rw [hLread, hUread, preparedParentPrintedQuadraticStencil_symbol D 1 _ _ w p hp]
    simp_rw [hJs]
    simp only [hν, hv, preparedParentPrintedQuadraticLocal, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have heq := quadratic_symbolEquivalent_of_diagonal D U L hUz hLz hbox
  have hφ := preparedParentCellProbe_summableFirst D le_rfl q
  have hform := heq.lowEquivalent_of_finiteAt (chartCellSamplingRadius_pos D 1)
    ((chartCellSamplingRadius_lt D 1).trans (by linarith [Real.pi_pos])) hU hL hκ.le hb' ht 0 φ hφ
  apply (hiff a z (ha.trans_le (min_le_left _ _)) hz q).mpr
  change (∑ i, (K i).lowForm 0 φ) = ∑ i, (J i).lowForm 0 φ
  rw [← finSum_lowForm_of_finiteAt K hκ.le hb' ht hK φ hφ,
    ← finSum_lowForm_of_finiteAt J hκ.le hb' ht hJ φ hφ]
  exact hform

end TiltedIsing.Impl.Reference.GMT17Printed
