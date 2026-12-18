-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticRemainderUniform
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingCompleteBlock
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCanonicalColorMass
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import Mathlib.Tactic

/-! # Counting uniform centered outgoing quadratic representatives -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators Classical

/-- Shell estimates used by a centered quadratic branch on an adapted chart.
The bound on one moved selected line retains the marked first moment. -/
structure HmsosSampledCenteredSourceShell
    (D : AdaptedInfraredCutoffData) (j : ℕ) (g : JetKernelOneStepPairingData D.shell.p)
    (κ c₁ cΓ C L : ℝ) where
  control : JetKernelTreeShellControl g κ (infraredScale D.shell j) c₁ cΓ
  displacement : control.HasDisplacementBound (2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell j)
  inverse_bound : 2 * ‖jetAdaptedMomentumInverse D‖ ≤ L
  line_nonneg : 0 ≤ C
  selected : ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (v : Fin (r + 1)) → Fin (a.words v).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (v : {v : Fin (r + 1) // v ≠ root}) (black : Bool) (u : ℤ × ℤ),
    let s := infraredScale D.shell j
    let row t := sourceRGSelectedAxisRow (sourceRGRescaledPairing g s) κ s
      (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
    Summable row ∧ ∑' t, row t ≤ C * s * (s * ‖rgIntegerDisplacement u‖)

/-- The contracted and retained sampling parts for a zero-jet column
share the same selection majorant. Both parts retain the inverse square of
the displacement reserve (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem centeredQuadraticOutgoingMajorant_le_localizedDatumBound
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    {s L c₁ cΓ C Csample b : ℝ}
    (hs : 0 ≤ s) (hΓ : 0 ≤ cΓ) (hc₁ : 0 ≤ c₁) (hSample : 0 ≤ Csample)
    (hb : 0 < b) (N : Fin (r + 1) → ℝ) (hN : ∀ i, 0 ≤ N i) :
    let a := d.family
    let q := d.pairs
    let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {f : Fin q ⊕ Fin q //
        Sum.elim a.blackVertex a.whiteVertex f = v}))
    let contractedBound := count * ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
      (∏ v ∈ Finset.univ.erase root, N v) * (max C c₁ * s) ^ r))
    let sampledBound := count * ((cΓ * s) ^ (q - r) * (Csample * (2 / b ^ 2) *
      (∏ v ∈ Finset.univ.erase root, N v) * (c₁ * s) ^ r))
    (2 * (contractedBound * N root + sampledBound * N root)) /
        (∏ v, ((a.words v).length.factorial : ℝ)) ≤
      sourceRGLocalizedDatumBound d s (2 * L + 1 / 2 + Csample / 2)
        c₁ cΓ C b N := by
  intro a q count contractedBound sampledBound
  let P : ℝ := ∏ v, N v
  let Q : ℝ := count * (cΓ * s) ^ (q - r)
  let h : ℝ := (max C c₁ * s) ^ r
  let l : ℝ := (c₁ * s) ^ r
  have he : (∏ v ∈ Finset.univ.erase root, N v) * N root = P := by
    rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
  have hl : l ≤ h := pow_le_pow_left₀ (mul_nonneg hc₁ hs)
    (mul_le_mul_of_nonneg_right (le_max_right C c₁) hs) _
  have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ => hN _
  have hQ : 0 ≤ Q := by dsimp only [Q, count]; positivity
  have hct : contractedBound * N root = Q * ((4 * L + 2) * (2 / b ^ 2) * P * h) := by
    dsimp only [contractedBound, Q, h]
    rw [← he]
    ring
  have hst : sampledBound * N root = Q * (Csample * (2 / b ^ 2) * P * l) := by
    dsimp only [sampledBound, Q, l]
    rw [← he]
    ring
  have hst' : sampledBound * N root ≤ Q * (Csample * (2 / b ^ 2) * P * h) := by
    rw [hst]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) hQ
  unfold sourceRGLocalizedDatumBound
  rw [renormalizedExternalExtractionCost_eq_one, one_mul]
  have hcount : count = (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => d.degree v + 2 - d.retained v)) : ℝ) := by
    dsimp only [count, a, q]
    simp only [d.capacity]
  rw [← hcount]
  simp only [← d.length]
  apply div_le_div_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  calc
    _ ≤ 2 * (Q * ((4 * L + 2) * (2 / b ^ 2) * P * h) +
        Q * (Csample * (2 / b ^ 2) * P * h)) := by
      rw [hct]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hst') (by norm_num)
    _ = _ := by
      dsimp only [Q, P, h]
      field_simp
      ring

set_option backward.isDefEq.respectTransparency false in
/-- At fixed complete and retained degrees, sum the centered zero-jet
quadratic representatives over canonical occurrence selections and colors.
The constants precede the adapted member and the arbitrary positive input
displacement reserve (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem centeredQuadraticOutgoingDegree_of_shellRows
    {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ Csample κ₀ : ℝ, 0 < Csample ∧ 0 < κ₀ ∧
    ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ → ∃ Cmoment : ℝ, 0 < Cmoment ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
    ∀ (j : ℕ) {c₁ cΓ C b ρ : ℝ} (L : ℝ) {g : JetKernelOneStepPairingData D.shell.p},
      0 < b → 0 < ρ → HmsosSampledCenteredSourceShell D j g κ c₁ cΓ C L →
    let s := infraredScale D.shell j
    ∀ ζ : ℂ,
    ∀ {r : ℕ} (_hr : 0 < r) (d e : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (_hd : d root = 0) (k : ℕ) (_he : ∑ i, e i = 2 * k + 2)
    (pivot : (i : Fin (r + 1)) → Fin (d i + 2)) (V : SourceRGRawKernel)
    (v : SourceRGRawSourceIndex), jetWordOrder v.2.1 = 0 →
    let U := Function.update (fun _ => V) root (sourceRGRawWeightedCoordinateKernel κ ρ s v)
    (∀ i, i ≠ root → ∀ α x t,
      ‖U i (d i + 2) α (fun f => x f + t)‖ = ‖U i (d i + 2) α x‖) →
    let mass i := sourceRGChildMassTerm (i = root) (pivot i) κ s b (U i)
    (∀ i, Summable (mass i)) →
    let Sel := JetKernelOneStepSelections (fun i => d i + 2) e
    let datum (S : Sel) (c : JetKernelOneStepColorFiber d e S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e S c
    let order (S : Sel) (c : JetKernelOneStepColorFiber d e S) :
        Fin 2 ≃ Fin ((datum S c).family.words root).length :=
      finCongr ((by rw [_hd, zero_add] : d root + 2 = 2).symm.trans ((datum S c).length root).symm)
    let n := 2 * k + 2
    let X := (Fin n → JetLeg) × (Fin n → ℤ × ℤ)
    ∃ raw : (S : Sel) → (c : JetKernelOneStepColorFiber d e S) →
        (Fin (datum S c).external → JetLeg) → (Fin (datum S c).external → ℤ × ℤ) → ℂ,
      (let out (S : Sel) (c : JetKernelOneStepColorFiber d e S) (u : X) :=
          sourceRGBilinearOutgoingTerm (raw S c) ζ κ ρ s k u;
        (∀ S c, Summable (out S c)) ∧
        (∑ S : Sel, ∑ c : JetKernelOneStepColorFiber d e S, ∑' u, out S c u) ≤
          (Cmoment * (s / 2)) *
          (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
          ((r + 1).factorial : ℝ)⁻¹ *
          ((∏ i, ((d i + 2).choose (e i) : ℝ)) *
            sourceRGBilinearOutgoingSelectionFactor d e s (2 * L + 1 / 2 + Csample / 2) c₁ cΓ C b * ∏ i, ∑' u, mass i u)) ∧
      (∀ (S : Sel) (c : JetKernelOneStepColorFiber d e S),
        SourceRGBilinearOutgoingRepresents D j g (datum S c) root (order S c) U (raw S c)) := by
  obtain ⟨Csample, κ₀, hCsample, hκ₀, hResult⟩ := sourceRGRawCenteredQuadraticRemainder_of_rows_uniform hM hJ
  refine ⟨Csample, κ₀, hCsample, hκ₀, ?_⟩
  intro κ hκ hcap
  obtain ⟨Cmoment, hCmoment, hstep⟩ := hResult hκ hcap
  refine ⟨Cmoment, hCmoment, ?_⟩
  intro D hDM hDJ hcut j c₁ cΓ C b ρ L g hb hρ H s ζ r hr d e root hd k he
    pivot V v hv U hU mass hmass Sel datum order n X
  have hs := H.control.scale_pos
  have hL : 0 ≤ L := (by positivity : 0 ≤ 2 * ‖jetAdaptedMomentumInverse D‖).trans
    H.inverse_bound
  let R := 2 * ‖jetAdaptedMomentumInverse D‖ * s
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hRL : R ≤ L * s := mul_le_mul_of_nonneg_right H.inverse_bound hs.le
  have hs₁ := (infraredScale_le_dStar D.shell j).trans hcut
  let N (S : Sel) (c : JetKernelOneStepColorFiber d e S) i :=
    ∑' u : Fin (d i + 2) → JetLeg × (ℤ × ℤ),
      if jetKernelOneStepWordColorMask (c.val i) (fun t => (u t).1) then mass i u else 0
  have hN (S : Sel) (c : JetKernelOneStepColorFiber d e S) i : 0 ≤ N S c i := by
    apply tsum_nonneg
    intro u
    dsimp only [mass, sourceRGChildMassTerm, jetPositionWeight]
    split_ifs <;> positivity
  have inputs (S : Sel) := sourceRGCenteredColorInputs_of_completeDegreeMass d e S root pivot
    κ s b U hU hmass
  have hdatum (A : Sel) (c : JetKernelOneStepColorFiber d e A) :=
    hstep D hDM hDJ hcut j hs₁ H.control H.line_nonneg hb hρ.le hR hL hRL
      H.displacement hr (datum A c) root k ((datum A c).external_eq.trans he)
      (fun i => Fin.cast ((datum A c).length i).symm (pivot i)) (order A c)
      V v hv (N A c) ζ ((inputs A).1 c)
      (fun h y l black u => H.selected (datum A c).family h root _ y l black u)
  choose raw hTest hSum hOut using hdatum
  refine ⟨raw, ?_, hTest⟩
  intro out
  refine ⟨hSum, ?_⟩
  let W := (Cmoment * (s / 2)) *
    (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
    ((r + 1).factorial : ℝ)⁻¹
  let T := sourceRGBilinearOutgoingSelectionFactor d e s (2 * L + 1 / 2 + Csample / 2) c₁ cΓ C b
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hT : 0 ≤ T := by
    have hΓ := H.control.gram_pos.le
    have hc₁ := H.control.line_pos.le
    dsimp only [T, sourceRGBilinearOutgoingSelectionFactor]
    positivity
  have hfactor (S : Sel) (c : JetKernelOneStepColorFiber d e S) :
      sourceRGLocalizedDatumBound (datum S c) s (2 * L + 1 / 2 + Csample / 2)
        c₁ cΓ C b (N S c) ≤ T * ∏ i, N S c i := by
    let z := datum S c
    have hdegree : (∑ i, (d i + 2)) = z.pairs + z.pairs + z.external := z.total_degree
    have hq : z.pairs = ((∑ i, (d i + 2)) - ∑ i, e i) / 2 := by
      rw [show z.external = ∑ i, e i from z.external_eq] at hdegree
      omega
    have hd' : z.degree = d := rfl
    have he' : z.retained = e := rfl
    unfold sourceRGLocalizedDatumBound T sourceRGBilinearOutgoingSelectionFactor
    dsimp only
    rw [renormalizedExternalExtractionCost_eq_one, one_mul]
    change _ / (∏ i, ((z.degree i + 2).factorial : ℝ)) ≤ _
    rw [hd', he', hq, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    apply le_of_eq
    ring
  calc
    _ ≤ ∑ S : Sel, ∑ c : JetKernelOneStepColorFiber d e S, W * (T * ∏ i, N S c i) := by
      refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun c _ => ?_
      let z := datum S c
      have hout := hOut S c
      have hcount := centeredQuadraticOutgoingMajorant_le_localizedDatumBound z root
        (L := L) (C := C) hs.le H.control.gram_pos.le H.control.line_pos.le hCsample.le hb
        (N S c) (hN S c)
      dsimp only at hcount
      have hdeg : z.external = n := z.external_eq.trans he
      let A := (Cmoment * (s / 2)) *
        (4 * (ρ * Real.sqrt (s / 2)) ^ z.external * ‖ζ⁻¹‖ ^ (z.external / 2)) *
        ((r + 1).factorial : ℝ)⁻¹
      have hA : A = W := by dsimp only [A, W]; rw [hdeg]
      have hA₀ : 0 ≤ A := by rw [hA]; exact hW
      refine hout.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hfactor S c) hW))
      rw [← hA]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hcount hA₀)
      dsimp only [A]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      apply le_of_eq
      ring
    _ ≤ ∑ _ : Sel, W * (T * ∏ i, ∑' u, mass i u) := by
      apply Finset.sum_le_sum
      intro S _
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inputs S).2 hT) hW
    _ = _ := by
      simp only [Sel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        jetKernelOneStepSelections_card]
      push_cast
      dsimp only [W, T]
      ring

set_option backward.isDefEq.respectTransparency false in
/-- The uniform centered estimate on the entire positive even retained box.
The same sampling constant pays the retained branches at every degree
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem centeredQuadraticOutgoingBlock_of_shellRows
    {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ Csample κ₀ : ℝ, 0 < Csample ∧ 0 < κ₀ ∧
    ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ → ∃ Cmoment : ℝ, 0 < Cmoment ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
    ∀ (j : ℕ) {c₁ cΓ C b ρ : ℝ} (L : ℝ) {g : JetKernelOneStepPairingData D.shell.p},
      0 < b → 0 < ρ → HmsosSampledCenteredSourceShell D j g κ c₁ cΓ C L →
    let s := infraredScale D.shell j
    ∀ ζ : ℂ,
    let Lout := 2 * L + 1 / 2 + Csample / 2
    ∀ {r : ℕ} (_hr : 0 < r) (d : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (hd : d root = 0) (E : Finset (Fin (r + 1) → ℕ))
    (k q : (Fin (r + 1) → ℕ) → ℕ),
    (∀ e ∈ E, (∀ i, e i ≤ d i + 2) ∧ (∑ i, e i) = 2 * k e + 2 ∧
      (∑ i, (d i + 2)) = 2 * q e + (2 * k e + 2) ∧ r ≤ q e) →
    ∀ (pivot : (i : Fin (r + 1)) → Fin (d i + 2)) (V : SourceRGRawKernel)
      (v : SourceRGRawSourceIndex), jetWordOrder v.2.1 = 0 →
    let U := Function.update (fun _ => V) root (sourceRGRawWeightedCoordinateKernel κ ρ s v)
    (∀ i, i ≠ root → ∀ α x t,
      ‖U i (d i + 2) α (fun f => x f + t)‖ = ‖U i (d i + 2) α x‖) →
    let mass i := sourceRGChildMassTerm (i = root) (pivot i) κ s b (U i)
    (∀ i, Summable (mass i)) →
    let Sel (e : E) := JetKernelOneStepSelections (fun i => d i + 2) e.val
    let datum (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e.val S c
    let order (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :
        Fin 2 ≃ Fin ((datum e S c).family.words root).length :=
      finCongr ((by rw [hd, zero_add] : d root + 2 = 2).symm.trans
        ((datum e S c).length root).symm)
    ∃ raw : (e : E) → (S : Sel e) → (c : JetKernelOneStepColorFiber d e.val S) →
        (Fin (datum e S c).external → JetLeg) → (Fin (datum e S c).external → ℤ × ℤ) → ℂ,
      (∀ e S c, SourceRGBilinearOutgoingRepresents D j g (datum e S c) root
        (order e S c) U (raw e S c)) ∧
      let W (e : E) (S : Sel e) (c : JetKernelOneStepColorFiber d e.val S) :=
        sourceRGBilinearOutgoingTerm (raw e S c) ζ κ ρ s (k e)
      (∀ e S c, Summable (W e S c)) ∧
      (∑ e : E, ∑ S : Sel e, ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' u, W e S c u) ≤
        (Cmoment * (s / 2)) * ((4 * Lout + 2) * (2 / b ^ 2)) *
          (jetKernelOneStepCountedBranching (fun i => d i + 2)
            ((ρ / ρ) * Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (max C c₁ / cΓ) *
            ∏ i, ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) *
              ∑' u, mass i u) := by
  obtain ⟨Csample, κ₀, hCsample, hκ₀, hResult⟩ := centeredQuadraticOutgoingDegree_of_shellRows hM hJ
  refine ⟨Csample, κ₀, hCsample, hκ₀, ?_⟩
  intro κ hκ hcap
  obtain ⟨Cmoment, hCmoment, hdegree⟩ := hResult hκ hcap
  refine ⟨Cmoment, hCmoment, ?_⟩
  intro D hDM hDJ hcut j c₁ cΓ C b ρ L g hb hρ H s ζ Lout
    r hr d root hd E k q hE pivot V v hv U hU mass hmass Sel datum order
  choose raw hOut hTest using fun (e : E) =>
    hdegree D hDM hDJ hcut j L hb hρ H ζ hr d e.val root hd (k e) (hE e e.property).2.1
      pivot V v hv hU hmass
  refine ⟨raw, fun e S c => hTest e S c, ?_⟩
  intro W
  let M i := ∑' u, mass i u
  have hM i : 0 ≤ M i := by
    apply tsum_nonneg
    intro u
    dsimp only [mass, sourceRGChildMassTerm, jetPositionWeight]
    split_ifs <;> positivity
  have hs := H.control.scale_pos
  have hL : 0 ≤ L := (by positivity : 0 ≤ 2 * ‖jetAdaptedMomentumInverse D‖).trans H.inverse_bound
  have hLout : 0 ≤ Lout := by dsimp only [Lout]; positivity
  let B (e : Fin (r + 1) → ℕ) :=
    (Cmoment * (s / 2)) *
      (4 * (ρ * Real.sqrt (s / 2)) ^ (2 * k e + 2) * ‖ζ⁻¹‖ ^ (k e + 1)) *
      ((r + 1).factorial : ℝ)⁻¹ *
      ((∏ i, ((d i + 2).choose (e i) : ℝ)) *
        sourceRGBilinearOutgoingSelectionFactor d e s Lout c₁ cΓ C b * ∏ i, M i)
  have hn (e : Fin (r + 1) → ℕ) : (2 * k e + 2) / 2 = k e + 1 := by omega
  have hbound (e : E) :
      (∑ S : Sel e, ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' u, W e S c u) ≤ B e := by
    simpa only [W, B, M, sourceRGBilinearOutgoingTerm, sub_zero, hn] using (hOut e).2
  refine ⟨fun e S c => (hOut e).1 S c, ?_⟩
  calc
    _ ≤ ∑ e : E, B e := Finset.sum_le_sum fun e _ => hbound e
    _ = ∑ e ∈ E, B e :=
      (Finset.sum_subtype E (fun _ => Iff.rfl) B).symm
    _ ≤ _ := by
      have hE' (e) (he : e ∈ E) : (∀ i, e i ≤ d i + 2) ∧
          (∑ i, e i) = 2 * (k e + 1) ∧
          (∑ i, (d i + 2)) = 2 * q e + 2 * (k e + 1) ∧ r ≤ q e := by
        obtain ⟨hle, hret, hdeg, hq⟩ := hE e he
        exact ⟨hle, by omega, by omega, hq⟩
      simpa only [B, Nat.mul_add, Nat.mul_one] using
        sourceRGBilinearOutgoing_selectionSum_le d E (fun e => k e + 1) q hE'
          M hM ζ hρ hρ.le hs hLout H.control.gram_pos H.control.line_pos.le hCmoment.le

set_option backward.isDefEq.respectTransparency false in
/-- Every complete-degree zero-jet quadratic column admits a signed outgoing
block with a common coefficient. The product uses the actual ordinary
masses, and the marked mass includes the displacement cost for every
positive reserve (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceQuadraticCompleteBlock_of_uniformShellRows
    {M J L : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hL : 0 ≤ L) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ → ∃ B : ℝ, 0 < B ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
    ∀ (j : ℕ) {c₁ cΓ C b ρ : ℝ} {g : JetKernelOneStepPairingData D.shell.p},
      0 < b → 0 < ρ → HmsosSampledCenteredSourceShell D j g κ c₁ cΓ C L →
    let s := infraredScale D.shell j
    ∀ (ζ : ℂ) (V : JetKernel D.shell.p) (v : SourceRGRawSourceIndex),
      jetWordOrder v.2.1 = 0 → V.FiniteAt κ ρ s →
    let U := sourceRGRawWeightedCoordinateKernel κ ρ s v
    let M := sourceRGChildMassTerm True (0 : Fin 2) κ s b U
    Summable M →
    ∀ {r : ℕ}, 0 < r → ∀ (f : Fin (r + 1) → ℕ) (root : Fin (r + 1))
      (hroot : f root = 2), (∀ i, 2 ≤ f i ∧ Even (f i)) →
    let a := (ρ / ρ) * Real.sqrt (‖ζ⁻¹‖ / 2)
    let N := V.oneStepInputDegreeMass κ ρ s
    let H (n : ℕ) := if n = 2 then (s * (ρ * Real.sqrt s) ^ 2 / 2) * ((2 / b ^ 2) * ∑' z, M z) else 0
    Nonempty (SourceRGBilinearOutgoingBlock D j g ζ κ ρ f root hroot
      (Function.update (fun _ => V.value) root U)
      (B *
        (jetKernelOneStepCountedBranching f a (Real.sqrt cΓ / ρ) (max C c₁ / cΓ) *
          ∏ i, Function.update (fun _ : Fin (r + 1) => N) root H i (f i)))) := by
  obtain ⟨Csample, κ₀, hCsample, hκ₀, hResult⟩ := centeredQuadraticOutgoingBlock_of_shellRows hM hJ
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hcap
  obtain ⟨Cmoment, hCmoment, hblock⟩ := hResult hκ hcap
  let Lout := 2 * L + 1 / 2 + Csample / 2
  let B := Cmoment / 2 * (4 * Lout + 2)
  have hB : 0 < B := by dsimp only [B, Lout]; positivity
  refine ⟨B, hB, ?_⟩
  intro D hDM hDJ hcut j c₁ cΓ C b ρ g hb hρ Hshell s ζ V v hv hV U M hMsum
    r hr f root hf heven a N H
  let d i := f i - 2
  have hd (i) : d i + 2 = f i := Nat.sub_add_cancel (heven i).1
  have hdroot : d root = 0 := by dsimp only [d]; rw [hf]
  let W := Function.update (fun _ : Fin (r + 1) => V.value) root U
  let pivot (i : Fin (r + 1)) : Fin (d i + 2) := 0
  let mass i := sourceRGChildMassTerm (i = root) (pivot i) κ s b (W i)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have htranslation (i : Fin (r + 1)) (hi : i ≠ root) :
      ∀ α x t, ‖W i (d i + 2) α (fun f => x f + t)‖ = ‖W i (d i + 2) α x‖ := by
    intro α x t
    rw [show W i = V.value from Function.update_of_ne hi ..]
    exact V.norm_translate _ α x t
  have hmarked (n : ℕ) (h : n = 0) (pin : Fin (n + 2)) :
      Summable (sourceRGChildMassTerm True pin κ s b U) ∧
        ((ρ * Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ)) *
          ∑' u, sourceRGChildMassTerm True pin κ s b U u = (ρ * Real.sqrt s) ^ 2 / 2 * ∑' z, M z := by
    subst n
    rw [sourceRGChildMassTerm_marked_pivot_eq pin (0 : Fin 2) κ s b U]
    exact ⟨hMsum, by simp only [M]; norm_num⟩
  have hm₁ i : Summable (mass i) := by
    by_cases hi : i = root
    · subst i
      simpa only [mass, W, Function.update_self, eq_self] using
        (hmarked (d root) hdroot (pivot root)).1
    · simpa only [mass, W, hi, Function.update_of_ne hi] using
        (sourceRGChildMassTerm_ordinary_of_finiteAt hV hρ hs b (d i) (pivot i)).1
  let H₀ (n : ℕ) := if n = 2 then (ρ * Real.sqrt s) ^ 2 / 2 * ∑' z, M z else 0
  have hm₂ i : ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) *
      ∑' u, mass i u = Function.update (fun _ : Fin (r + 1) => N) root H₀ i (f i) := by
    by_cases hi : i = root
    · subst i
      simpa only [mass, W, Function.update_self, eq_self, H₀, hf, ite_true] using
        (hmarked (d root) hdroot (pivot root)).2
    · have h := sourceRGChildMassTerm_ordinary_weighted_of_finiteAt hV hρ hs b (d i)
          ((hd i).symm ▸ (heven i).2) (pivot i)
      conv at h => rhs; rw [hd i]
      simpa only [mul_pow, mass, W, hi, Function.update_of_ne hi, N] using h
  let E := sourceRGBilinearOutgoingRetained d
  let k (e : Fin (r + 1) → ℕ) := (∑ i, e i) / 2 - 1
  let q (e : Fin (r + 1) → ℕ) := ((∑ i, (d i + 2)) - ∑ i, e i) / 2
  have hE (e) (he : e ∈ E) := sourceRGBilinearOutgoingRetained_spec
    (fun i => (hd i).symm ▸ (heven i).2) he
  obtain ⟨raw, htest, hsum, hle⟩ := hblock D hDM hDJ hcut j L hb hρ Hshell ζ
    hr d root hdroot E k q hE pivot V.value v hv htranslation hm₁
  let R (z : SourceRGBilinearOutgoingSector f) := raw z.1 z.2.1 z.2.2
  refine ⟨⟨R, fun z => htest z.1 z.2.1 z.2.2, fun z => hsum z.1 z.2.1 z.2.2, ?_⟩⟩
  change (∑' z : SourceRGBilinearOutgoingSector f, ∑' u,
    sourceRGBilinearOutgoingTerm (R z) ζ κ ρ s z.orderExcess u) ≤ _
  dsimp only [SourceRGBilinearOutgoingSector]
  rw [Summable.tsum_sigma (Summable.of_finite), tsum_fintype]
  have hsum_finite (e : E) :
      (∑' z : Σ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
        JetKernelOneStepColorFiber d e.val S, ∑' u,
          sourceRGBilinearOutgoingTerm (R ⟨e, z⟩) ζ κ ρ s (k e) u) =
        ∑ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
          ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' u,
            sourceRGBilinearOutgoingTerm (raw e S c) ζ κ ρ s (k e) u := by
    rw [Summable.tsum_sigma (Summable.of_finite), tsum_fintype]
    exact Finset.sum_congr rfl fun S _ => tsum_fintype _
  refine (le_of_eq (Finset.sum_congr rfl fun e _ => hsum_finite e)).trans (hle.trans_eq ?_)
  change (Cmoment * (s / 2)) * ((4 * Lout + 2) * (2 / b ^ 2)) *
      (jetKernelOneStepCountedBranching (fun i => d i + 2) a (Real.sqrt cΓ / ρ) (max C c₁ / cΓ) *
        ∏ i, ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) *
          ∑' u, mass i u) = _
  simp_rw [hm₂]
  have hcount := congrArg
    (fun degrees => jetKernelOneStepCountedBranching degrees a (Real.sqrt cΓ / ρ) (max C c₁ / cΓ))
    (show (fun i => d i + 2) = f from funext hd)
  rw [hcount]
  have hprod (P : ℕ → ℝ) :
      (∏ i, Function.update (fun _ : Fin (r + 1) => N) root P i (f i)) =
        P (f root) * ∏ i ∈ Finset.univ.erase root, N (f i) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => Function.update (fun _ : Fin (r + 1) => N) root P i (f i))
      (Finset.mem_univ root), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod H₀, hprod H]
  simp only [H, H₀, hf, ite_true]
  dsimp only [B]
  ring

end TiltedIsing.Impl.RG
