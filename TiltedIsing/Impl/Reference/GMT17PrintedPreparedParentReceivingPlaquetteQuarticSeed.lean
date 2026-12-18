-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuartic
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFreshFibreMismatch
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFreshFibreMismatch
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFreshFibreNormalization
import TiltedIsing.Impl.Reference.GMT17NativeChartBareReadout
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredForest
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticRemainder
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondSinglePlaquette
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import all TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import TiltedIsing.Impl.RG.JetKernelCanonicalLocal
import Mathlib.Tactic

/-! # The quartic test of the shell-one plaquette seed -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem barePlaquette_value_eq_zero_of_ne_four (a : ℝ)
    (n : ℕ) (hn : n ≠ 4) (α : Fin n → JetLeg) (x : Fin n → Position) :
    (printedPreparedBareTerm a .plaquette).value n α x = 0 := by
  by_cases h : n < 6
  · by_cases h₂ : n = 2
    · subst n
      simp [printedPreparedBareTerm, chartCellBare_quadratic_zero]
    · apply JetKernel.support
      rintro ⟨hpos, ⟨m, hm⟩, _⟩
      omega
  · simp [printedPreparedBareTerm, printedBareAddress, h]

private theorem barePlaquette_pinned_support (a : ℝ) (α : Fin 4 → JetLeg) :
    (Function.support (fun x : RGAnchoredPositionTuple 3 =>
      (printedPreparedBareTerm a .plaquette).value 4 α x.val)).Finite := by
  classical
  let y (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :=
    chartSiteCell (chartCellSite (α 0).1 0 - plaquetteOffset (σ 0) + plaquetteOffset (σ i))
  let Y (σ : Equiv.Perm (Fin 4)) : RGAnchoredPositionTuple 3 :=
    ⟨y σ, by
      change chartSiteCell (chartCellSite (α 0).1 0 -
        plaquetteOffset (σ 0) + plaquetteOffset (σ 0)) = 0
      rw [sub_add_cancel, chartSiteCell_cellSite]⟩
  refine (Set.finite_range Y).subset ?_
  intro x hx
  have hm (i : Fin 4) : (α i).2 = JetMultiIndex.zero := by
    by_contra hn
    apply hx
    change (printedPreparedBareTerm a .plaquette).value 4 α x.val = 0
    have hn' : ¬ ∀ j, (α j).2 = JetMultiIndex.zero := fun h => hn (h i)
    simp [printedPreparedBareTerm, chartCellBare, hn']
  have he := printedPreparedBareTerm_eq_translatedPermutations a BareEndpoint.plaquette
    (show Function.Injective plaquetteOffset by decide) (fun i => (α i).1) x.val
  change (printedPreparedBareTerm a .plaquette).value 4
      (fun i : Fin 4 => ((α i).1, JetMultiIndex.zero)) x.val =
      BareEndpoint.plaquette.activity a *
        (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          ∑' t : Position, if ∀ i : Fin 4, t + plaquetteOffset (σ i) =
            chartCellSite (α i).1 (x.val i) then (1 : ℂ) else 0) *
        ∏ i : Fin 4, chartCellWeight (α i).1 (x.val i) at he
  have hα : (fun i => ((α i).1, JetMultiIndex.zero)) = α :=
    funext fun i => Prod.ext rfl (hm i).symm
  rw [hα] at he
  have ht : ∃ σ : Equiv.Perm (Fin 4), ∃ t : Position,
      ∀ i, t + plaquetteOffset (σ i) = chartCellSite (α i).1 (x.val i) := by
    by_contra hn
    apply hx
    change (printedPreparedBareTerm a .plaquette).value 4 α x.val = 0
    have hzero (σ : Equiv.Perm (Fin 4)) (t : Position) :
        (if ∀ i : Fin 4, t + plaquetteOffset (σ i) =
          chartCellSite (α i).1 (x.val i) then (1 : ℂ) else 0) = 0 :=
      ite_eq_right (fun H => hn ⟨σ, t, H⟩)
    rw [he]
    simp only [hzero, tsum_zero, mul_zero,
      Finset.sum_const_zero, zero_mul]
  obtain ⟨σ, t, ht⟩ := ht
  have h₀ : t = chartCellSite (α 0).1 0 - plaquetteOffset (σ 0) := by
    apply eq_sub_of_add_eq
    have h0 : x.val (0 : Fin 4) = 0 := x.property
    have H := ht 0
    rw [h0] at H
    exact H
  refine ⟨σ, Subtype.ext (funext fun i => ?_)⟩
  change chartSiteCell (chartCellSite (α 0).1 0 - plaquetteOffset (σ 0) +
    plaquetteOffset (σ i)) = x.val i
  rw [← h₀, ht i, chartSiteCell_cellSite]

private theorem barePlaquette_normalized_finiteAt (a z κ b s : ℝ) :
    ((printedPreparedBareTerm a .plaquette).normalize (1 + (z : ℂ))).FiniteAt κ b s := by
  classical
  let K := (printedPreparedBareTerm a .plaquette).normalize (1 + (z : ℂ))
  change K.normAt κ b s < ⊤
  rw [K.normAt_eq_coefficientMass, ENNReal.tsum_sigma', tsum_eq_single 2]
  swap
  · intro n hn
    have hv (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Position) :
        K.value (n + 2) α x = 0 := by
      simp [K, JetKernel.normalize, barePlaquette_value_eq_zero_of_ne_four a
        (n + 2) (by omega : n + 2 ≠ 4)]
    simp [JetKernel.coefficientNormMass, hv]
  rw [ENNReal.tsum_prod', tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro α _
  let S := (barePlaquette_pinned_support a α).toFinset
  rw [tsum_eq_sum (s := S)]
  · apply ENNReal.sum_lt_top.mpr
    intro x _
    unfold JetKernel.coefficientNormMass
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.mpr (by norm_num [Nat.factorial]))) ENNReal.ofReal_lt_top
  · intro x hx
    have hz : (printedPreparedBareTerm a .plaquette).value 4 α x.val = 0 := by
      simpa only [S, Set.Finite.mem_toFinset, Function.notMem_support] using hx
    simp [JetKernel.coefficientNormMass, K, JetKernel.normalize, hz]

private theorem receivingQuadratic_value_eq_zero_of_ne_two
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi)
    (n : ℕ) (hn : n ≠ 2) (a : Fin n → JetLeg) (x : Fin n → Position) :
    (printedPreparedQuadraticCorrection D l K).value n a x = 0 := by
  unfold printedPreparedQuadraticCorrection
  split
  · rfl
  · apply quadraticTrim_support D l _ _ n hn a x
    intro m hm b y
    have hloc : (chartTwoStartUnitCandidate D).loc = .sine := rfl
    have hJ (c : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ) :
        (preparedParentPrintedQuadraticStencil D l c v).value m b y = 0 :=
      preparedParentQuadraticRow_value_of_ne_two _ m hm b y
    simp [KernelChart.embed, hloc, JetKernel.add, JetKernel.finSum,
      JetKernel.smul, JetKernel.localize, jetLocalQuadratic, jetLocalQuartic,
      JetKernel.onsite, hm, hJ, sineSlope_value_eq_zero_of_ne_two _ _ _ hm]

private theorem printedPreparedBarePlaquette_quartic_readout (a z s : ℝ) :
    (((printedPreparedBareTerm a .plaquette).normalize (1 + (z : ℂ))).localReadout s).quartic =
      rescaleEven z 1 * ((bareCoordinate a : ℂ) / 2) := by
  let K := printedPreparedBareTerm a .plaquette
  have hval : K.value 4 = (chartCellBare a).value 4 := by
    funext α x
    simp [K, printedPreparedBareTerm, printedBareAddress]
  have hsym : K.symbol 3 id 0 = (chartCellBare a).symbol 3 id 0 := by
    simp only [JetKernel.symbol, hval]
  change (K.normalize (1 + (z : ℂ))).symbol 3 id 0 = _
  rw [JetKernel.symbol_normalize, hsym,
    show (chartCellBare a).symbol 3 id 0 = _ from chartCellBare_quartic_readout a s]
  simp [rescaleEven, inv_pow, Complex.ofReal_add]

private theorem localQuartic_charge_hasSum {m : ℕ} (w : ℝ) (q : Probe m 4) :
    let A := Matrix.of fun γ i : Fin 4 => chartMajoranaInverseEntry γ (q.color i)
    HasSum (fun t : Position => (w : ℂ) * A.det *
      ∏ i, packetAt (q.packet i) (t - chartCellSite (q.color i) 0))
      (∑ γ : Fin 4 → Fin 4, localQuartic m w 1 (preparedParentChargeProbe q γ)) := by
  classical
  intro A
  let p (t : Position) (i : Fin 4) :=
    packetAt (q.packet i) (t - chartCellSite (q.color i) 0)
  refine (hasSum_sum (s := Finset.univ) fun γ _ =>
    printedQuartic_tested_integral (preparedParentChargeProbe q γ) w).congr_fun fun t => ?_
  have ht (γ : Fin 4 → Fin 4) :
      (Matrix.of fun a i : Fin 4 => if (preparedParentChargeProbe q γ).color i = a then
        packetAt ((preparedParentChargeProbe q γ).packet i) t else 0) =
        Matrix.of (fun a i => if γ i = a then A a i * p t i else 0) := by
    ext a i
    simp only [Matrix.of_apply, preparedParentChargeProbe, preparedParentChargePacket_at]
    split_ifs with hi
    · simp [A, p, hi]
    · rfl
  simp_rw [ht, ← Finset.mul_sum]
  have hdet : ∑ γ : Fin 4 → Fin 4,
      (Matrix.of fun a i : Fin 4 => if γ i = a then A a i * p t i else 0).det =
      (A * Matrix.diagonal (p t)).det := by
    simp only [Matrix.det_apply', Matrix.of_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.mul_sum, Finset.sum_eq_single (fun i => σ i)]
    · simp [Matrix.mul_diagonal]
    · intro γ _ hγ
      have hn : ∃ i, γ i ≠ σ i := by
        by_contra! he
        exact hγ (funext he)
      obtain ⟨i, hi⟩ := hn
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    · simp
  rw [hdet, Matrix.det_mul, Matrix.det_diagonal, mul_assoc]

/-- On a positive-shell receiver, the sampled local quartic agrees with the
printed two-start packet test, including repeated or permuted charge labels. -/
theorem printedPrepared_localQuartic_lowForm_eq (D : InfraredShellData)
    {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hml : chartCellSamplingRadius D m ≤ chartCellSamplingRadius D l)
    (w : ℝ) (q : Probe m 4) :
    (preparedParentPrintedQuarticKernel D l w).lowForm 2 (preparedParentCellProbe D q) =
      printedPreparedFibreFactor 4 *
        ∑ γ : Fin 4 → Fin 4, localQuartic m w 1 (preparedParentChargeProbe q γ) := by
  classical
  let K := preparedParentPrintedQuarticKernel D l w
  let φ := preparedParentCellProbe D q
  let B := Matrix.of fun γ i : Fin 4 => chartMajoranaInverseEntry γ i
  let A := Matrix.of fun γ i : Fin 4 => chartMajoranaInverseEntry γ (q.color i)
  have hsum := (localQuartic_charge_hasSum w q).tsum_eq
  change (∑' t : Position, (w : ℂ) * A.det *
      ∏ i, packetAt (q.packet i) (t - chartCellSite (q.color i) 0)) = _ at hsum
  by_cases hq : Function.Injective q.color
  · let π : Equiv.Perm (Fin 4) := Equiv.ofBijective q.color
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hq, rfl⟩)
    let u : Probe m 4 := ⟨id, fun i => q.packet (π.symm i)⟩
    have hcolor (i : Fin 4) : q.color (π.symm i) = i := π.apply_symm_apply i
    have hφ : preparedParentCellProbe D u = fun i => φ (π.symm i) := by
      funext i α
      simp [preparedParentCellProbe, φ, u, hcolor]
    have hperm : φ = fun i => preparedParentCellProbe D u (π i) := by
      rw [hφ]
      simp
    have hL := printedPreparedFresh_lowForm_eq_evenAnchors D hl hm hml
      (w : ℂ) u rfl
    change K.lowForm 2 (preparedParentCellProbe D u) = _ at hL
    have hdet : A.det = (Equiv.Perm.sign π : ℂ) / 4 := by
      change (B.submatrix id π).det = _
      rw [Matrix.det_permute', show B.det = 1 / 4 from chartMajoranaInverseEntry_det]
      ring
    have hp (t : Position) :
        (∏ i, packetAt (q.packet i) (t - chartCellSite (q.color i) 0)) =
        ∏ i, packetAt (u.packet i) (t - chartCellSite i 0) := by
      simpa [u, hcolor] using
        (Equiv.prod_comp π.symm (fun i => packetAt (q.packet i)
          (t - chartCellSite (q.color i) 0))).symm
    rw [hdet] at hsum
    simp_rw [hp, tsum_mul_left] at hsum
    have he := printedPrepared_packet_anchors_eq_two_even_of_le_four (n := 3)
      hm (by decide) u (fun i => -chartCellSite i 0)
    dsimp only at he
    simp only [neg_add_eq_sub] at he
    rw [he] at hsum
    change K.lowForm 2 φ = _
    rw [hperm, K.lowForm_permute, hL, ← hsum, printedPreparedFibreFactor_four]
    ring
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hq
    have hd : A.det = 0 := Matrix.det_zero_of_column_eq hne (fun k => by simp [A, hij])
    have hright : (∑ γ : Fin 4 → Fin 4,
        localQuartic m w 1 (preparedParentChargeProbe q γ)) = 0 := by
      rw [← hsum, hd]
      simp
    rw [hright, mul_zero]
    have hterm (a : Fin 4 → JetLeg) (x : Fin 4 → Position) :
        K.value 4 a x * (∏ k, φ.jetValue k (a k) (x k)) = 0 := by
      by_cases hc : ∀ k, (a k).1 = q.color k
      · have hn (σ : Equiv.Perm (Fin 4)) : a ∘ σ ≠ jetQuarticWord := by
          intro he
          have h (k : Fin 4) : q.color k = σ.symm k := by
            have h' := congrArg Prod.fst (congrFun he (σ.symm k))
            simpa [Function.comp_def, jetQuarticWord, hc] using h'
          exact hne (σ.symm.injective ((h i).symm.trans (hij.trans (h j))))
        have hδ : jetWordDelta jetQuarticWord a = 0 := by
          by_contra h
          obtain ⟨σ, hσ⟩ := jetWordDelta_nonzero _ _ h
          exact hn σ hσ
        have hK : K.value 4 a x = 0 := by
          have hC : (preparedParentCarryKernel (chartCellSamplingRadius D l) w).value 4 a x = 0 := by
            change jetAntisymmetrize
              (jetRestoreRelative chartCellFermi
                (preparedParentCarryRelative (chartCellSamplingRadius D l) w)) 4 a x = 0
            unfold jetAntisymmetrize
            simp [jetRestoreRelative, preparedParentCarryRelative, hn]
          change (jetLocalQuartic chartCellFermi ((w : ℂ) / 2)).value 4 a x + _ = 0
          rw [hC, add_zero, jetLocalQuartic, JetKernel.onsite_value]
          simp [hδ]
        rw [hK, zero_mul]
      · obtain ⟨k, hk⟩ := not_forall.mp hc
        have hzero : φ.jetValue k (a k) (x k) = 0 := by
          change (((preparedParentCellPacket D
            (if q.color k = (a k).1 then q.packet k else _) _).jet _).value (jetShellSite _)) = 0
          rw [ite_eq_right (Ne.symm hk)]
          exact freshPacket_zero_value D m _ _ _
        rw [Finset.prod_eq_zero (Finset.mem_univ k) hzero, mul_zero]
    change K.lowForm 2 φ = 0
    simp [JetKernel.lowForm, hterm]

/-- In degree four the actual shell-one seed address of the unary bare
plaquette gives the signed printed remainder on the common ordered
packet test. Its own field-normalized constant quartic is subtracted
exactly once. -/
theorem printedPreparedBarePlaquette_seedQuartic (D : InfraredShellData)
    (a z : ℝ) (q : Probe 1 4) :
    let S := printedPreparedShellOneSeed D a z
    let P := (BareEndpoint.plaquette.words a 0).flatMap (prepareWord z)
    (S.term (.inl .plaquette)).lowForm 2 (preparedParentCellProbe D q) =
      printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
        torusPairing (preparedParentChargeProbe q γ) (TreeWords.symbol P 1 γ) := by
  intro S P
  obtain ⟨κ, hκ, hsub⟩ := preparedParentInheritedQuartic_lowForm_of_finiteAt
  let K := (printedPreparedBareTerm a .plaquette).normalize (1 + (z : ℂ))
  have hK : K.FiniteAt (Real.sqrt 2 * κ) 1 (infraredScale D 1) :=
    barePlaquette_normalized_finiteAt a z _ _ _
  let φ := preparedParentCellProbe D q
  let w : ℝ := -(bareCoordinate a / (1 + z) ^ 2)
  let e : BareEndpoint := .plaquette
  have hW : (w : ℂ) = -(rescaleEven z 1 * (bareCoordinate a : ℂ)) := by
    simp [w, rescaleEven, div_eq_mul_inv, mul_comm]
  have hC : -(2 * (K.localReadout (infraredScale D 1)).quartic) = (w : ℂ) := by
    rw [printedPreparedBarePlaquette_quartic_readout, hW]
    ring
  have hcopy :
      (S.term (.inl .plaquette)).lowForm 2 φ =
        (((chartTwoStartUnitCandidate D).rem 1 K).add
          (preparedParentInheritedQuarticMark D 1 K)).lowForm 2 φ := by
    change (printedPreparedReceivingRepresentative D 1 K).lowForm 2 φ = _
    have H := receivingQuadratic_value_eq_zero_of_ne_two D 1 K 4 (by decide)
    simp only [printedPreparedReceivingRepresentative, JetKernel.lowForm, JetKernel.add,
      show 2 + 2 = 4 by decide, H, add_zero]
  have hquartic := hsub D 1 le_rfl 1 le_rfl K hK le_rfl φ
    (preparedParentCellProbe_summableFirst D le_rfl q)
  dsimp only at hquartic
  rw [hcopy, hquartic, hC, printedPrepared_localQuartic_lowForm_eq D le_rfl le_rfl le_rfl w q]
  have hKraw : K.lowForm 2 φ =
      rescaleEven z 1 * (printedPreparedBareTerm a .plaquette).lowForm 2 φ := by
    have hval (α : Fin 4 → JetLeg) (x : Fin 4 → Position) :
        K.value 4 α x =
          ((printedPreparedBareTerm a .plaquette).smul (rescaleEven z 1)).value 4 α x := by
      change (1 + (z : ℂ))⁻¹ ^ 2 * _ = rescaleEven z 1 * _
      simp [rescaleEven, inv_pow, Complex.ofReal_add]
    rw [show K.lowForm 2 φ =
      ((printedPreparedBareTerm a .plaquette).smul (rescaleEven z 1)).lowForm 2 φ by
      simp only [JetKernel.lowForm, show 2 + 2 = 4 by decide, hval], JetKernel.lowForm_smul]
  have hbare := printedPreparedBareTerm_lowForm_eq_chargePacket D le_rfl a e
    (by exact (show Function.Injective plaquetteOffset by decide)) q
  change (printedPreparedBareTerm a .plaquette).lowForm 2 φ = _ at hbare
  rw [hKraw, hbare]
  have htest (γ : Fin 4 → Fin 4) :
      torusPairing (preparedParentChargeProbe q γ) (TreeWords.symbol P 1 γ) =
        rescaleEven z 1 * torusPairing (preparedParentChargeProbe q γ)
          ((e.words a 0).symbol 1 γ) + localQuartic 1 w 1 (preparedParentChargeProbe q γ) := by
    let Q := preparedParentChargeProbe q γ
    let A := (e.words a 0).symbol 1 γ
    let B := localQuarticSymbol w γ
    have hS (p : FreeMomenta 3) :
        TreeWords.symbol P 1 γ (torusConservingMomenta γ p) =
          rescaleEven z 1 * A (torusConservingMomenta γ p) + B (torusConservingMomenta γ p) := by
      rw [printedPreparedBarePlaquette_quartic_symbol D a z γ p]
      dsimp only [A, B, localQuarticSymbol]
      rw [hW, Complex.ofReal_one]
      simp only [e]
      ring
    have he : torusPairing Q (TreeWords.symbol P 1 γ) =
        torusPairing Q (fun k => rescaleEven z 1 * A k + B k) := by
      unfold torusPairing
      congr 1
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with p
      exact congrArg (fun y => y * _) (hS p)
    have hA : Continuous (fun k => rescaleEven z 1 * A k) :=
      (TreeWords.continuous_symbol _ _ _).const_mul _
    have hB : Continuous B := continuous_const
    rw [he, torusPairing_add_continuous Q _ B hA hB, torusPairing_const_mul]
    rfl
  simp_rw [htest, Finset.sum_add_distrib, ← Finset.mul_sum, e, BareEndpoint.degree]
  ring <;> rfl

private theorem barePlaquette_fast_value_four_eq_zero
    (g : JetKernelOneStepPairingData chartCellFermi) (a : ℝ)
    (i : JetKernelOneStepCanonicalSelfIndex) (α : Fin 4 → JetLeg) (x : Fin 4 → Position) :
    (JetKernel.oneStepCanonicalSelf g i (printedPreparedBareTerm a .plaquette)).value 4 α x = 0 := by
  let d := i.datum
  let K := printedPreparedBareTerm a .plaquette
  by_cases he : 4 = d.external
  swap
  · exact jetCanonicalSelf_value_eq_zero_of_ne g i K 4 α x he
  have hl := jetKernelOneStep_single_word_length d.family
  change (d.family.words 0).length = d.pairs + d.pairs + d.external at hl
  have hp : 0 < d.pairs := i.pairs_pos
  have hN : (d.family.words 0).length ≠ 4 := by omega
  have hprod (v) : jetKernelOneStepInputProduct d.family
      (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) v = 0 := by
    rw [jetKernelOneStepInputProduct, Fin.prod_univ_one]
    unfold jetKernelOneStepMaskedInput
    split
    · exact barePlaquette_value_eq_zero_of_ne_four a _ hN _ _
    · rfl
  have hval (b : Fin d.external → JetLeg) (y : Fin d.external → Position) :
      (JetKernel.oneStepCanonicalSelf g i K).value d.external b y = 0 := by
    change (JetKernel.oneStepColorContraction g 1 d (fun _ => K)).value d.external b y = 0
    rw [JetKernel.oneStepColorContraction_value]
    simp [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, hprod]
  generalize hn : (4 : ℕ) = n at α x ⊢
  have H : n = d.external := hn.symm.trans he
  revert α x
  rw [H]
  exact hval

private theorem receivingRepresentative_value_four_eq_zero
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi) (hK : K.value 4 = 0) :
    (printedPreparedReceivingRepresentative D l K).value 4 = 0 := by
  let A := chartTwoStartUnitCandidate D
  let c := K.localReadout (infraredScale D l)
  letI sampler : JetSamplingKernel := chartCellSampler
  have hc : c.quartic = 0 := by
    change K.symbol 3 id 0 = 0
    simp [JetKernel.symbol, hK]
  have hE : (A.embed l c).value 4 = 0 := by
    funext α x
    have hloc : A.loc = .sine := rfl
    simp [KernelChart.embed, hloc, hc, JetKernel.add, JetKernel.finSum, JetKernel.smul,
      JetKernel.localize, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite,
      sineSlope_value_eq_zero_of_ne_two _ _ _ (by decide : 4 ≠ 2)]
  have hV : (K.add ((A.embed l c).smul (-1))).value 4 =
      (JetKernel.zero chartCellFermi).value 4 := by
    funext α x
    simp [JetKernel.add, JetKernel.smul, JetKernel.zero, hK, hE]
  have hT := nativeTrim_value_four_eq_of_eq D l _ _ hV
  have hzero : (JetKernel.zero chartCellFermi).IsIrrelevant :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  rw [hzero.trim_eq D l] at hT
  have hM : preparedParentInheritedQuarticMark D l K = JetKernel.zero chartCellFermi := by
    have hr : preparedParentCarryKernel (chartCellSamplingRadius D l) 0 =
        JetKernel.zero chartCellFermi := by
      apply JetKernel.ofRelative_eq_zero
      intro n a x
      rcases n with _ | _ | _ | _ | n <;> simp [preparedParentCarryRelative, preparedParentCarryPairRow]
    change (@JetKernel.trim chartCellSampler _
      (preparedParentCarryKernel (chartCellSamplingRadius D l) (-(2 * c.quartic))) D l) = _
    rw [hc, mul_zero, neg_zero, hr, hzero.trim_eq D l]
  funext α x
  have hR : ((chartTwoStartUnitCandidate D).rem l K).value 4 α x = 0 :=
    congrFun (congrFun hT α) x
  simp [printedPreparedReceivingRepresentative, JetKernel.add, hR, hM, JetKernel.zero,
    receivingQuadratic_value_eq_zero_of_ne_two D l K 4 (by decide)]

/-- The degree-four signed fibre of the actual shell-one plaquette
seed is the prepared printed placement sum on each common charge test.
There is one all-slow address and all genuine fast addresses have
vanishing four-leg output. -/
theorem printedPreparedShellOnePlaquetteFibre_quartic_hasSum
    (D : InfraredShellData) (a z : ℝ) (q : Probe 1 4) :
    let S := printedPreparedShellOneSeed D a z
    let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
    let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
      (S.term i.val).lowForm 2 (preparedParentCellProbe D q))
      (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
        ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 1 γ)) := by
  classical
  intro S τ past
  let v : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} := ⟨.inl .plaquette, rfl⟩
  let g : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  have hs := hasSum_single v (f := fun i => (S.term i.val).lowForm 2 (preparedParentCellProbe D q))
    (fun u hu => by
      rcases u with ⟨u, htag⟩
      rcases u with e | ⟨i, e⟩ | ⟨n, d, es⟩
      · have he : e = .plaquette := congrArg (fun t : ShellTree 0 => t.2 0) htag
        subst e
        exact False.elim (hu (Subtype.ext rfl))
      · have he : e = .plaquette := congrArg (fun t : ShellTree 0 => t.2 0) htag
        subst e
        let K := (JetKernel.oneStepCanonicalSelf g i (printedPreparedBareTerm a .plaquette)).normalize
          (1 + (z : ℂ))
        have hK : K.value 4 = 0 := by
          funext α x
          simp [K, JetKernel.normalize, barePlaquette_fast_value_four_eq_zero]
        change (printedPreparedReceivingRepresentative D 1 K).lowForm 2 _ = 0
        simp [JetKernel.lowForm, receivingRepresentative_value_four_eq_zero D 1 K hK]
      · have he : n + 1 = 0 := congrArg Sigma.fst htag
        omega)
  have hp (p : τ.Positions 0) :
      τ.words a 0 past 0 p =
        BareEndpoint.plaquette.words a 0 ++
          contractFastChildren 0 0 (fun _ : Fin 1 => BareEndpoint.plaquette.words a 0) := by
    dsimp only [τ]
    rw [ShellTree.words]
    change contractChildren 0 0 (Fin.cases (BareEndpoint.plaquette.words a 0)
      (fun i : Fin 0 => BareEndpoint.plaquette.words a (0 + (p.2 i).1))) = _
    have h (i : Fin 1) : i = 0 := Subsingleton.elim _ _
    have hC : Fin.cases (BareEndpoint.plaquette.words a 0)
        (fun i : Fin 0 => BareEndpoint.plaquette.words a (0 + (p.2 i).1)) =
        fun _ : Fin 1 => BareEndpoint.plaquette.words a 0 := by
      funext i
      rw [h i]
      rfl
    rw [hC]
    rfl
  have hF (γ : Fin 4 → Fin 4) (k : Fin 4 → Momentum) :
      TreeWords.symbol
        ((contractFastChildren 0 0 (fun _ : Fin 1 => BareEndpoint.plaquette.words a 0)).flatMap
          (prepareWord z)) 1 γ k = 0 := by
    unfold TreeWords.symbol
    apply List.sum_eq_zero
    intro u hu
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hu
    obtain ⟨M, hM, hQ⟩ := List.mem_flatMap.mp hQ
    unfold contractFastChildren at hM
    obtain ⟨f, _, hf⟩ := List.mem_flatMap.mp hM
    have hdeg := contractFastWord_unary_degree_lt 0 0 _ hf
    have hkeep := prepareWord_mem_degree hQ
    have hone : ((fun _ : Fin 1 => BareEndpoint.plaquette.words a 0) 0).get (f 0) =
        ⟨1, ⟨BareEndpoint.plaquette.activity a, fun i => bareFieldAt (plaquetteOffset i)⟩⟩ := by
      have hm := List.get_mem ((fun _ : Fin 1 => BareEndpoint.plaquette.words a 0) 0) (f 0)
      simpa [BareEndpoint.words, BareEndpoint.degree, BareEndpoint.sites] using hm
    rw [hone] at hdeg
    exact dite_eq_right (by dsimp at hdeg; omega)
  have hsymbol (p : τ.Positions 0) (γ : Fin 4 → Fin 4) :
      TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 1 γ =
        TreeWords.symbol ((BareEndpoint.plaquette.words a 0).flatMap (prepareWord z)) 1 γ := by
    funext k
    rw [hp, List.flatMap_append, TreeWords.symbol_append_eq, hF, add_zero]
  letI : Unique (τ.Positions 0) :=
    ⟨⟨((), fun i => Fin.elim0 i)⟩, fun x => Prod.ext (Subsingleton.elim _ _)
      (funext fun i => Fin.elim0 i)⟩
  have hseed := printedPreparedBarePlaquette_seedQuartic D a z q
  change (S.term v.val).lowForm 2 (preparedParentCellProbe D q) = _ at hseed
  rw [hseed] at hs
  simpa only [hsymbol, tsum_fintype, Fintype.sum_unique] using hs

end TiltedIsing.Impl.Reference.GMT17Printed
