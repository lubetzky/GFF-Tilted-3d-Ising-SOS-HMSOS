-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchCanonical
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineAddressContraction
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchHistory

import Mathlib.Tactic

/-! # Sine component bounds for an explicit old-unit pairing -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- A finite signed component expansion at any controlled old-unit pairing. -/
theorem KernelChart.sineColorContraction_eq_componentSum_of_pairing
    (D : KernelChart) (hD : D.loc = .sine) {j r : ℕ}
    (H : Hist (j + 1)) (R : KernelRoots D.p)
    (g : JetKernelOneStepPairingData D.p)
    (d : JetKernelOneStepColorDatum (r + 1))
    (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) {κ b s c₁ cΓ : ℝ}
    (P : JetKernelTreeShellControl g κ s c₁ cΓ) (hb : 0 < b) :
    let K (i : Fin (r + 1)) (u : sineAddressComponents (a i)) :=
      D.sineInputComponent H R (a i) u
    (∀ i u, (K i u).FiniteAt κ b s) →
    let z := KernelChart.z H
    let U := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) z).smul (-1))).insert
      ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize (1 + z)⁻¹)
    JetKernel.oneStepColorContraction g (r + 1) d (fun i => U.term (a i)) =
      JetKernel.finSum (fun u : (i : Fin (r + 1)) → sineAddressComponents (a i) =>
        JetKernel.oneStepColorContraction g (r + 1) d (fun i => K i (u i))) := by
  intro K hK z U
  let I (i : Fin (r + 1)) := sineAddressComponents (a i)
  have hsum (i : Fin (r + 1)) : JetKernel.tsum (K i) = U.term (a i) := by
    apply JetKernel.ext_value
    funext n α x
    simpa only [JetKernel.tsum, K, tsum_fintype] using
      ((D.oldUnitSineInput_value_eq_sum hD H R n α x).2 (a i)).symm
  have hn (i : Fin (r + 1)) : (∑' u : I i, (K i u).normAt κ b s) < ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun u _ => hK i u)
  have he := P.vertex_tsum b hb d I K hn
  simp_rw [hsum] at he
  refine he.trans ?_
  apply JetKernel.ext_value
  funext n α x
  simp only [JetKernel.tsum, JetKernel.finSum, tsum_fintype]
  apply Finset.sum_congr
  · ext u
    simp
  · intro u _
    rfl

theorem KernelChart.sinePreparedBranch_eq_componentSum_of_pairing
    (D : KernelChart) (hD : D.loc = .sine) {j r : ℕ}
    (H : Hist (j + 1)) (R : KernelRoots D.p)
    (g : JetKernelOneStepPairingData D.p)
    (d : JetKernelOneStepColorDatum (r + 2))
    (a : Fin (r + 2) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) {κ b s c₁ cΓ : ℝ}
    (P : JetKernelTreeShellControl g κ s c₁ cΓ) (hb : 0 < b)
    (hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤)
    (hne : 1 + KernelChart.z H ≠ 0) :
    let ζ := 1 + KernelChart.z H
    let U := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
      ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹)
    let c := ((r + 2).factorial : ℂ)⁻¹
    (JetKernel.oneStepColorContraction (rescalePairing g ζ) (r + 2) d
      (fun i => (U.term (a i)).normalize ζ)).smul c =
      JetKernel.finSum (fun u : (i : Fin (r + 2)) → sineAddressComponents (a i) =>
        ((JetKernel.oneStepColorContraction g (r + 2) d
          (fun i => D.sineInputComponent H R (a i) (u i))).normalize ζ).smul c) := by
  intro ζ U c
  have h := D.sineColorContraction_eq_componentSum_of_pairing hD H R g d a P hb
    (fun i u => D.sineInputComponent_finiteAt_of_joined H R κ b s P.kappa_nonneg P.scale_pos hR (a i) u)
  rw [JetKernel.oneStepColorContraction_fieldUnits _ _ _ _ hne, h]
  apply JetKernel.ext_value
  funext n α x
  simp only [JetKernel.finSum, JetKernel.smul, JetKernel.normalize, Finset.mul_sum]
  apply Finset.sum_congr
  · ext u
    simp
  · intro u _
    rfl

private theorem wickSineCompleteCoefficient_eq_zero_of_input_zero
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g : JetKernelOneStepPairingData p) (s : ℝ)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (α : Fin (q + q + (n + 1)) → JetLeg)
    (hzero : ∀ x : Fin (q + q + (n + 1)) → Pt,
      jetKernelOneStepInputProduct d
        (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) (fun i => (α i, x i)) = 0) :
    wickSineCompleteCoefficient d h g s mask K α = 0 := by
  funext x
  unfold wickSineCompleteCoefficient
  calc
    _ = ∑' _ : Fin (q + q) → JetLeg × Pt, (0 : ℂ) := by
      apply tsum_congr
      intro u
      let z := jetKernelOneStepOccurrences u (α ∘ Fin.natAdd (q + q)) x.val
      change (if (fun i => (z i).1) = α then wickSineCompleteRow d h g s mask K z else 0) = 0
      split_ifs with hz
      · have he : z = fun i => (α i, (z i).2) :=
          funext fun i => Prod.ext (congrFun hz i) rfl
        have hprod := hzero (fun i => (z i).2)
        rw [← he] at hprod
        rw [wickSineCompleteRow, hprod, zero_mul]
      · rfl
    _ = _ := by simp

/-- The one-history positive bound on the actual address components.
Each child slice retains its color mask, so the later canonical color
sum charges each permitted complete label once. -/
theorem KernelChart.sineComponent_historyMass_le_of_pairing [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p)
        (g : JetKernelOneStepPairingData D.p) (gap : ℕ),
        JetSamplingKernel.Valid D.shell (j + 1 + (gap + 1)) →
        ∀ {s c₁ cΓ radius b : ℝ}
            (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (_hS : S.HasDisplacementBound radius) (_hr : 0 ≤ radius)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        ∀ {r q n : ℕ} [Nontrivial (Fin (r + 1))]
            (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
            (_hdeg : ∀ i, 2 ≤ (d.words i).length)
            (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
            (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
            (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
            (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
            (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
            (u : (i : Fin (r + 1)) → sineAddressComponents (a i))
            (α : Fin (q + q + (n + 1)) → JetLeg)
            (loss : ℝ) (ζ : Fin (gap + 1) → ℂ) (_hζ : ∀ i, ‖ζ i‖ ≤ (2 : ℝ) ^ loss),
        let k := j + 1 + (gap + 1)
        let t := infraredScale D.shell k
        let J : Fin (n + 1) → JetLeg := α ∘ Fin.natAdd (q + q)
        let K i := D.sineInputComponent H R (a i) (u i)
        let active i := (D.sineInputSlopeComponent H R (a i) (u i)).isSome
        let word i := fun k => α ((d.words i).get k)
        let N i := if mask i (word i) then D.sineComponentLabelBudget H R (a i) (u i) κ s (word i) else 0
        let E := (2 : ℝ) ^ ((2 - ((n + 1 : ℕ) : ℝ) / 2) * ((gap : ℝ) + 1)) *
          ‖(∏ i, ζ i) ^ (n + 1)‖
        let B := (cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
          (∏ i, if active i then radius else 1) * ∏ i, N i
        let coef := wickSineCompleteCoefficient d h g s mask K α
        wickSineCompleteRetainedMass κ s coef ≤ ENNReal.ofReal B ∧
        ENNReal.ofReal (E * (t / s) ^ jetWordOrder J) *
          ((if jetIrrelevantWord J then wickSineCompleteRetainedMass κ t coef else 0) +
            ∑ v ∈ wickSineTrimBranches J, wickSineCompleteSampleMass D.shell k κ coef v.1 v.2) ≤
          ENNReal.ofReal ((1 + C * (wickSineTrimBranches J).card) * B *
            shortMemoryVertexDecay loss (n + 1) gap) := by
  obtain ⟨cap, hcap, hbound⟩ := wickHistory_sine_fixedTrimMass_le_of_primitiveRows
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbound κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro D j H R g gap hvalid s c₁ cΓ radius b S hS hr hs hb hR hline r q n _ d hdeg h root pivot hpin
    mask a u α loss ζ hζ k t J K active word N E B coef
  let A (x : Fin (q + q + (n + 1)) → Pt) :=
    jetKernelOneStepInputProduct d
      (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) (fun i => (α i, x i))
  by_cases hzero : ∀ x, A x = 0
  · have hc : coef = 0 := wickSineCompleteCoefficient_eq_zero_of_input_zero d h _ s mask K α hzero
    simp [hc, wickSineCompleteRetainedMass, wickSineCompleteSampleMass]
  · have hmask (i : Fin (r + 1)) : mask i (word i) := by
      by_contra hi
      apply hzero
      intro x
      unfold A jetKernelOneStepInputProduct
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact ite_eq_right hi
    obtain ⟨L, hL⟩ := (D.sineLeaves_or_zero_of_componentLabels H R d h mask a u s α).resolve_left hzero
    have hactive i : (L i).isSome = active i := by
      have he := congrArg Option.isSome (hL i).1
      simpa only [Option.isSome_map, active] using he
    have hfin i : (K i).FiniteAt κ b s :=
      D.sineInputComponent_finiteAt_of_joined H R κ b s hκ.le S.scale_pos hR (a i) (u i)
    have hchild i := D.sineComponentLabelBudget_centered_of_joined H R κ b s hb S.scale_pos hR
      d mask i a u (pivot i) (hdeg i) (L i) α (hL i).1
      (fun leaf he => ((hL i).2 leaf he).2.1)
    exact hbound D.shell (j + 1) gap hvalid S hS hr hs d h root pivot hpin
      mask K active α N loss ζ hζ b hb hfin hdeg L hactive
      (fun i leaf he => ((hL i).2 leaf he).1)
      (fun i leaf he => ((hL i).2 leaf he).2.1)
      (fun i j => hline _ _ _ _)
      (fun i => (hchild i).1) (fun i => by
        unfold N
        rw [ite_eq_left (hmask i)]
        exact (hchild i).2)

/-- The complete-label sum has one product of disjoint child budgets
per actual compatible history. The assignment count bounds
their multiplicity without an additional tree or color factor. -/
theorem KernelChart.sineComponent_completeLabelSum_le_of_pairing [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p)
        (g : JetKernelOneStepPairingData D.p) (gap : ℕ),
        JetSamplingKernel.Valid D.shell (j + 1 + (gap + 1)) →
        ∀ {s c₁ cΓ radius b : ℝ}
            (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (_hS : S.HasDisplacementBound radius) (_hr : 0 ≤ radius)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        ∀ {r q n : ℕ} [Nontrivial (Fin (r + 1))]
            (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
            (_hdeg : ∀ i, 2 ≤ (d.words i).length)
            (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
            (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
            (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
            (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
            (u : (i : Fin (r + 1)) → sineAddressComponents (a i))
            (loss : ℝ) (ζ : Fin (gap + 1) → ℂ) (_hζ : ∀ i, ‖ζ i‖ ≤ (2 : ℝ) ^ loss),
        let k := j + 1 + (gap + 1)
        let t := infraredScale D.shell k
        let K i := D.sineInputComponent H R (a i) (u i)
        let A (i : Fin (r + 1)) (word : Fin (d.words i).length → JetLeg) :=
          (if (D.sineInputSlopeComponent H R (a i) (u i)).isSome then radius else 1) *
            (if mask i word then D.sineComponentLabelBudget H R (a i) (u i) κ s word else 0)
        let E := (2 : ℝ) ^ ((2 - ((n + 1 : ℕ) : ℝ) / 2) * ((gap : ℝ) + 1)) *
          ‖(∏ i, ζ i) ^ (n + 1)‖
        let C₀ := (cΓ * s) ^ (q - r) * (c₁ / s) ^ r
        let F (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
            (α : Fin (q + q + (n + 1)) → JetLeg) :=
          let J := α ∘ Fin.natAdd (q + q)
          let coef := wickSineCompleteCoefficient d h g s mask K α
          ENNReal.ofReal (E * (t / s) ^ jetWordOrder J) *
            ((if jetIrrelevantWord J then wickSineCompleteRetainedMass κ t coef else 0) +
              ∑ v ∈ wickSineTrimBranches J, wickSineCompleteSampleMass D.shell k κ coef v.1 v.2)
        let G (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
            (α : Fin (q + q + (n + 1)) → JetLeg) :=
          wickSineCompleteRetainedMass κ s (wickSineCompleteCoefficient d h g s mask K α)
        let N := (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim d.blackVertex d.whiteVertex j = v})) : ℝ)
        (∑ h, ∑ α, G h α) ≤ ENNReal.ofReal (N * (C₀ * ∏ i, ∑ word, A i word)) ∧
        (∑ h, ∑ α, F h α) ≤ ENNReal.ofReal
          (N *
            ((1 + C * (4 * Fintype.card JetMultiIndex : ℕ)) *
              (C₀ * shortMemoryVertexDecay loss (n + 1) gap) * ∏ i, ∑ word, A i word)) := by
  obtain ⟨cap, hcap, hbound⟩ := KernelChart.sineComponent_historyMass_le_of_pairing
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbound κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro D j H R g gap hvalid s c₁ cΓ radius b S hS hr hs hb hR hline r q n _ d hdeg root pivot hpin
    mask a u loss ζ hζ k t K A E C₀ F G N
  have hC₀ : 0 ≤ C₀ := by
    dsimp only [C₀]
    exact mul_nonneg (pow_nonneg (mul_nonneg S.gram_pos.le S.scale_pos.le) _)
      (pow_nonneg (div_nonneg S.line_pos.le S.scale_pos.le) _)
  let B := C₀ * shortMemoryVertexDecay loss (n + 1) gap
  have hB : 0 ≤ B := mul_nonneg hC₀ (Real.rpow_nonneg (by norm_num) _)
  have hA i word : 0 ≤ A i word := by
    dsimp only [A]
    exact mul_nonneg (by split_ifs <;> positivity)
      (by
        split_ifs
        · unfold KernelChart.sineComponentLabelBudget
          split
          · exact wickChildLabelBudget_nonneg _ _ _ _
          · unfold wickSineSlopeLabelSlice
            split_ifs <;> positivity
        · exact le_rfl)
  have hsumHist (Q : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex → ENNReal)
      (J : ℝ) (hJ : 0 ≤ J) (hQ : ∀ h, Q h ≤ ENNReal.ofReal J) :
      (∑ h, Q h) ≤ ENNReal.ofReal (N * J) := by
    calc
      _ ≤ ∑ _h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex,
          ENNReal.ofReal J := Finset.sum_le_sum (fun h _ => hQ h)
      _ = ENNReal.ofReal ((Nat.card
          (JetKernelOneStepWickHistories d.blackVertex d.whiteVertex) : ℝ) * J) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hJ)]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by
          dsimp only [N]
          exact_mod_cast jetKernelOneStep_wick_histories_card_le d.blackVertex d.whiteVertex) hJ)
  have hprod : 0 ≤ ∏ i, ∑ word, A i word :=
    Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun word _ => hA i word))
  constructor
  · apply hsumHist (fun h => ∑ α, G h α) _ (mul_nonneg hC₀ hprod)
    intro h
    calc
      _ ≤ ∑ α : Fin (q + q + (n + 1)) → JetLeg,
          ENNReal.ofReal (C₀ * ∏ i, A i (fun l => α ((d.words i).get l))) := by
        apply Finset.sum_le_sum
        intro α _
        refine (hbound D H R g gap hvalid S hS hr hs hb hR hline d hdeg h root pivot hpin
          mask a u α loss ζ hζ).1.trans_eq ?_
        congr 1
        dsimp only [A, C₀]
        rw [Finset.prod_mul_distrib]
        ring
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ =>
          mul_nonneg hC₀ (Finset.prod_nonneg (fun i _ => hA i _)))]
        rw [← Finset.mul_sum, wickCompleteLabels_sum_product]
  · apply hsumHist (fun h => ∑ α, F h α) _
      (mul_nonneg (mul_nonneg (by positivity) hB) hprod)
    intro h
    apply wickSineFixedTrim_sum_completeLabels_le_of_rows d (F h) A C B hC.le hB hA
    intro α
    refine (hbound D H R g gap hvalid S hS hr hs hb hR hline d hdeg h root pivot hpin
      mask a u α loss ζ hζ).2.trans_eq ?_
    congr 1
    dsimp only [A, B, C₀]
    rw [Finset.prod_mul_distrib]
    ring
/-- The complete-label branching count bounds the pre-trim norm
of the actual signed, exterior-projected component. The exterior
average, field and sibling factorial, the old-unit ratio, and the
assignment multiplicity appear on the same component. -/
theorem KernelChart.sineComponent_pretrimMass_le_of_pairing [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p)
        (g : JetKernelOneStepPairingData D.p) (gap : ℕ),
        JetSamplingKernel.Valid D.shell (j + 1 + (gap + 1)) →
        ∀ {s c₁ cΓ radius b : ℝ}
            (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (_hS : S.HasDisplacementBound radius) (_hr : 0 ≤ radius)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        ∀ {r q m : ℕ} [Nontrivial (Fin (r + 1))]
            (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + m))
            (hm : 2 ≤ m)
            (heven : ∀ i, Even (d.words i).length)
            (_hdeg : ∀ i, 2 ≤ (d.words i).length)
            (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
            (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (⟨0, by omega⟩ : Fin m))
            (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
            (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
            (u : (i : Fin (r + 1)) → sineAddressComponents (a i))
            (ζ : ℂ),
        let K i := D.sineInputComponent H R (a i) (u i)
        let A (i : Fin (r + 1)) (word : Fin (d.words i).length → JetLeg) :=
          (if (D.sineInputSlopeComponent H R (a i) (u i)).isSome then radius else 1) *
            (if mask i word then D.sineComponentLabelBudget H R (a i) (u i) κ s word else 0)
        let W := b ^ m * (s / 2) ^ ((m : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (m / 2)‖ *
          ‖((r + 1).factorial : ℂ)⁻¹‖ *
          (‖jetKernelOneStepDatumNormalization d‖ / (m.factorial : ℝ))
        let C₀ := (cΓ * s) ^ (q - r) * (c₁ / s) ^ r
        let N := (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim d.blackVertex d.whiteVertex j = v})) : ℝ)
        let o := ((JetKernel.oneStepMaskedContraction g d hm heven mask K).smul
          ((r + 1).factorial : ℂ)⁻¹).normalize ζ
        (wickJoinedReweight o κ s).pretrimNorm κ b s ≤
          if Nonempty (JetKernelOneStepWickHistories d.blackVertex d.whiteVertex) then
            ENNReal.ofReal (W * (N * (C₀ * ∏ i, ∑ word, A i word))) else 0 := by
  obtain ⟨cap, hcap, hbound⟩ := KernelChart.sineComponent_completeLabelSum_le_of_pairing
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbound κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro D j H R g gap hvalid s c₁ cΓ radius b S hS hr hs hb hR hline r q m _ d hm
  obtain ⟨n, rfl⟩ : ∃ n, m = (n + 1) + 1 := ⟨m - 2, by omega⟩
  intro heven hdeg root pivot hpin mask a u ζ K A W C₀ N o
  have hfin i : (K i).FiniteAt κ b s :=
    D.sineInputComponent_finiteAt_of_joined H R κ b s hκ.le S.scale_pos hR (a i) (u i)
  have H₁ := sineBranch_pretrim_le_completeLabelSum_of_finite d S mask K hκ.le hb hfin
    hdeg heven root pivot hpin ζ
  have H₂ := (hbound D H R g gap hvalid S hS hr hs hb hR hline d hdeg root pivot hpin mask a u
    0 (fun _ => 1) (fun _ => by simp)).1
  have hW : 0 ≤ W := by
    have hs' := S.scale_pos
    dsimp only [W]
    positivity
  by_cases h : Nonempty (JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
  · rw [ite_eq_left h]
    exact H₁.trans ((mul_le_mul_right H₂ (ENNReal.ofReal W)).trans_eq (ENNReal.ofReal_mul hW).symm)
  · rw [ite_eq_right h]
    haveI : IsEmpty (JetKernelOneStepWickHistories d.blackVertex d.whiteVertex) := not_nonempty_iff.mp h
    exact H₁.trans (by simp)
private theorem sineBranch_reindex_child_color {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (i : Fin r) (A : (Fin (d.degree i + 2) → JetLeg) → ℝ) :
    (∑ l : Fin (d.family.words i).length → JetLeg, if d.mask i l then
      A (fun k => l (Fin.cast (d.length i).symm k)) else 0) =
    ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A l else 0 := by
  let e : (Fin (d.degree i + 2) → JetLeg) ≃ (Fin (d.family.words i).length → JetLeg) :=
    Equiv.arrowCongr (finCongr (d.length i)).symm (Equiv.refl _)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro l _
  change (if d.mask i (fun k => l (Fin.cast (d.length i) k)) then
    A (fun k => l (Fin.cast (d.length i) (Fin.cast (d.length i).symm k))) else 0) = _
  simp only [Fin.cast_cast, Fin.cast_eq_self, d.mask_original]

/-- One literal branching component is bounded by the canonical
positive assignment weight times its disjoint dimensionless slices. -/
theorem KernelChart.sineComponent_canonicalPretrim_le_of_pairing [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
        (g : JetKernelOneStepPairingData D.p),
        JetSamplingKernel.Valid D.shell (j + 2) →
        ∀ {s c₁ cΓ radius b : ℝ}
            (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (_hS : S.HasDisplacementBound radius) (_hr : 0 ≤ radius)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        ∀ {r : ℕ} (d : JetKernelOneStepColorDatum (r + 2))
            (a : Fin (r + 2) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
            (u : (i : Fin (r + 2)) → sineAddressComponents (a i))
            (ζ : ℂ), ζ ≠ 0 →
        let K i := D.sineInputComponent H R (a i) (u i)
        let o := ((JetKernel.oneStepColorContraction g (r + 2) d K).smul
          ((r + 2).factorial : ℂ)⁻¹).normalize ζ
        let P (i : Fin (r + 2)) (l : Fin (d.degree i + 2) → JetLeg) :=
          sineBranchDegreeWeight b s (d.degree i + 2) * D.sineInputChargedSlice H R
            (a i) (u i) κ s radius l
        (wickJoinedReweight o κ s).pretrimNorm κ b s ≤ ENNReal.ofReal
          (sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ) *
            ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then P i l else 0) := by
  obtain ⟨cap, hcap, hbound⟩ := KernelChart.sineComponent_pretrimMass_le_of_pairing
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbound κ hκ hκcap
  intro D j H R g hvalid s c₁ cΓ radius b S hS hr hs hb hR hline r d a u ζ hζ K o P
  have hm : 2 ≤ d.external := d.nonconstant
  obtain ⟨root, pivot, hpin⟩ := d.retained_pivot_exists ⟨0, by omega⟩
  have heven i : Even (d.family.words i).length := by rw [d.length]; exact d.even i
  have hdeg i : 2 ≤ (d.family.words i).length := by rw [d.length]; omega
  have hc := hbound D H R g 0 hvalid S hS hr hs hb hR hline
    (r := r + 1) (q := d.pairs) (m := d.external) d.family hm heven hdeg root pivot hpin d.mask a u ζ
  refine hc.trans ?_
  split_ifs with hn
  · obtain ⟨hist⟩ := hn
    have hlen := wickSpanningTrees_card hist.1.property
    have hpair := contractionHistory_le hist.2.val
    simp only [Fintype.card_fin, Finset.length_toList] at hlen hpair
    have hpair' : r + 2 - 1 ≤ d.pairs := by omega
    have hengineering := sineBranchWeight_eq_engineering_of_history d hpair' b s c₁ cΓ ζ
      hb S.scale_pos S.gram_pos hζ
    dsimp only at hengineering
    apply le_of_eq
    congr 1
    have hsum (i : Fin (r + 2)) :
        (∑ word : Fin (d.family.words i).length → JetLeg,
          (if (D.sineInputSlopeComponent H R (a i) (u i)).isSome then radius else 1) *
            (if d.mask i word then D.sineComponentLabelBudget H R (a i) (u i) κ s word else 0)) =
        ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          D.sineInputChargedSlice H R (a i) (u i) κ s radius l else 0 := by
      rw [← sineBranch_reindex_child_color d i (D.sineInputChargedSlice H R (a i) (u i) κ s radius)]
      apply Finset.sum_congr rfl
      intro word _
      have hcast {f g : ℕ} (e : f = g) (l : Fin f → JetLeg) :
          D.sineInputChargedSlice H R (a i) (u i) κ s radius l =
            D.sineInputChargedSlice H R (a i) (u i) κ s radius
              (fun k : Fin g => l (Fin.cast e.symm k)) := by subst g; simp
      by_cases hl : d.mask i word
      · simpa only [hl, ite_true, KernelChart.sineInputChargedSlice] using hcast (d.length i) word
      · simp only [hl, ite_false, mul_zero]
    -- Pull the common child degree weight through its finite color sum.
    have hP (i : Fin (r + 2)) : (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        P i l else 0) = sineBranchDegreeWeight b s (d.degree i + 2) *
          ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
            D.sineInputChargedSlice H R (a i) (u i) κ s radius l else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      split_ifs <;> simp [P]
    let L (i : Fin (r + 2)) :=
      ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        D.sineInputChargedSlice H R (a i) (u i) κ s radius l else 0
    let M (i : Fin (r + 2)) :=
      ∑ word : Fin (d.family.words i).length → JetLeg,
        (if (D.sineInputSlopeComponent H R (a i) (u i)).isSome then radius else 1) *
          (if d.mask i word then D.sineComponentLabelBudget H R (a i) (u i) κ s word else 0)
    let W := b ^ d.external * (s / 2) ^ ((d.external : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ (d.external / 2)‖ * ‖((r + 2).factorial : ℂ)⁻¹‖ *
      (‖jetKernelOneStepDatumNormalization d.family‖ / (d.external.factorial : ℝ))
    let V := (cΓ * s) ^ (d.pairs - (r + 1)) * (c₁ / s) ^ (r + 1)
    let T := (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
        Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ)
    let N := (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i => d.degree i + 2 - d.retained i)) : ℝ)
    let weight := sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ)
    have hTN : T = N := by
      exact congrArg (fun v : Fin (r + 2) → ℕ =>
        (Nat.card (JetKernelOneStepAssignedWickTrees v) : ℝ)) (funext d.capacity)
    have hM : (∏ i, M i) = ∏ i, L i :=
      Finset.prod_congr rfl (fun i _ => hsum i)
    have hWP : W * V * N = weight * ∏ i, sineBranchDegreeWeight b s (d.degree i + 2) := by
      simpa only [show r + 2 - 1 = r + 1 by omega] using hengineering
    calc
      _ = W * (T * (V * ∏ i, M i)) := rfl
      _ = (W * V * N) * ∏ i, L i := by rw [hM, hTN]; ring
      _ = _ := by rw [hWP]; simp only [hP, Finset.prod_mul_distrib, mul_assoc]; rfl
  · exact bot_le

end TiltedIsing.Impl.RG.Packet3
