-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceRows
public import TiltedIsing.Impl.RG.SelectedPlaneInputTupleMajorant
import all TiltedIsing.Impl.RG.FiniteWindowActivityFibre
import all TiltedIsing.Impl.RG.SelectedPlaneInputTupleMajorant
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedMeasure
import Mathlib.Tactic

/-! # A common occurrence price at any fixed labelled source order -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1
open TiltedIsing.Impl.Grassmann

variable {n m : ℕ} {out : Fin n → SelectedPlaneLeg}

/-- Weighted incoming activity for the word degrees that can occur with a fixed number
of retained source labels. -/
@[expose] noncomputable def markedInputActivity (cap : ℕ) (κ A δ : ℝ) (j : ℕ)
    (v : SelectedPlaneWords) (p : PlaneInputIndex) : ℝ≥0∞ :=
  let ⟨f,l,β,c⟩ := p
  let R := ((2 : ℝ)^j)⁻¹
  let K := ∑ i, (selectedPlaneDirections (β i)).length
  if Even f ∧ 0 < f ∧ l ≤ cap then
    ENNReal.ofReal ((A * Real.sqrt R)^f * R^(K+l) / R^2 * δ^l / l.factorial) *
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(v f l β c).variation
  else 0

private theorem markedShapePayment (B κ A δ : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    (col : Fin m → Fin 3) (hB : 0 ≤ B) (ha : 0 < A) (hd : 0 < δ)
    (hA : 32 * Real.sqrt (384 / Real.pi^2) ≤ A)
    (d : SelectedPlaneShape (m := m) out) (N : ℕ)
    (hn : N ≤ n.factorial * 2^(∑ i, d.fields i) * m.factorial) :
    (N : ℝ≥0∞) * shapeMajorant B κ j v col d ≤
      ENNReal.ofReal (rowConstant ((2^j : ℝ)⁻¹) δ n m
        (ordinaryJetOrder (selectedPlaneDirections ∘ out))) * ENNReal.ofReal B ^ d.r *
      ∏ i, markedInputActivity m κ A δ j v (inputTuple col d.r ⟨d,rfl⟩ i) := by
  rcases isEmpty_or_nonempty (histories d) with h|hne
  · simp [shapeMajorant]
  have hq : d.r ≤ d.q := by
    let H : histories d := Classical.choice hne
    have ht : H.1.val.toList.length = d.r :=
      wickSpanningTrees_toList_length H.1.val H.1.property
    exact ht.symm.le.trans (contractionHistory_le H.2.val)
  have hh : Nat.card (histories d) ≤ (d.r+1).factorial * 4^(∑ i, d.fields i) := by
    rcases Nat.eq_zero_or_pos d.r with hr|hr
    · have hu {s q : ℕ} (b w : Fin q → Fin s) (hs : s = 1) :
          Nat.card (JetKernelOneStepWickHistories b w) ≤ 1 := by
        subst s
        exact (jetKernelOneStep_wick_histories_card_le b w).trans (assignedWickTrees_card_le_one _)
      exact (hu (selectedPlaneOccurrenceFamily d).blackVertex
        (selectedPlaneOccurrenceFamily d).whiteVertex (by omega)).trans
          (Nat.one_le_iff_ne_zero.mpr (by positivity))
    · exact selectedPlaneShape_history_card_le_degreeReserve_of_pos d hr
  let R := ((2:ℝ)^j)⁻¹
  let G : ℝ := 384 / Real.pi^2
  let L := ordinaryJetOrder (selectedPlaneDirections ∘ out)
  let dirs := fun i l => selectedPlaneDirections (d.legs i l)
  let k := fun i => ordinaryJetOrder (dirs i)
  let K := (∑ i, (dirs (d.pick (.inl i)).1 (d.pick (.inl i)).2).length) +
    ∑ i, (dirs (d.pick (.inr (.inl i))).1 (d.pick (.inr (.inl i))).2).length
  have hk : K + L = ∑ i, k i := by
    have ho : (fun i => dirs (d.pick (.inr (.inr i))).1 (d.pick (.inr (.inr i))).2) =
        selectedPlaneDirections ∘ out := by
      funext i
      exact congrArg selectedPlaneDirections (d.output i)
    have ho' := (ordinaryJetOrder_eq_retained_add_contracted d.pick dirs).symm
    rw [ho, ← Nat.add_assoc] at ho'
    exact ho'
  have hs : m = ∑ i, d.sources i := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr d.sourceSlots
  have hf : 2*d.q+n = ∑ i, d.fields i := by
    simpa only [two_mul, add_assoc, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
      using Fintype.card_congr d.pick
  have hR : 0 < R := by unfold R; positivity
  have hg : 1 ≤ G := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  let c (i) := (A * Real.sqrt R)^(d.fields i) * R^(k i + d.sources i) / R^2 *
    δ^(d.sources i) / (d.sources i).factorial
  let w (i) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y)
    ∂(selectedPlaneVertexInput d v col i).variation
  have ei (i) : markedInputActivity m κ A δ j v (inputTuple col d.r ⟨d,rfl⟩ i) =
      ENNReal.ofReal (c i) * w i := by
    have hsi : d.sources i ≤ m := (Finset.single_le_sum (fun l _ => Nat.zero_le (d.sources l))
      (Finset.mem_univ i)).trans hs.symm.le
    change (if Even (d.fields i) ∧ 0 < d.fields i ∧ d.sources i ≤ m then
      ENNReal.ofReal (c i) * w i else 0) = _
    exact if_pos ⟨d.fields_even i, d.fields_positive i, hsi⟩
  let t := (B/R)^d.r * (G*R)^(d.q-d.r) * (2*R)^K
  let z := (((d.r+1).factorial : ℝ) * n.factorial)⁻¹
  let C := rowConstant R δ n m L
  have hz : ‖selectedPlaneOccurrenceFactor d‖ₑ = ENNReal.ofReal z := by
    rw [← ofReal_norm, selectedPlaneOccurrenceFactor, norm_inv, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast]
  have hc : 0 ≤ C := by unfold C rowConstant; positivity
  have hnz : 0 ≤ z := by unfold z; positivity
  have ht : (N : ℝ) * Nat.card (histories d) * z * t ≤ C * B^d.r * ∏ i, c i :=
    scalarPayment d.fields k d.sources R δ A B G hR hd ha hB hg hA hs hf hq hk
      (selectedPlaneShape_fastDirectionDegree_le_twoFields d) hn hh
  have h := ENNReal.ofReal_le_ofReal ht
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ) * Nat.card (histories d) * z),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ) * Nat.card (histories d)),
    ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity : 0 ≤ C * B^d.r),
    ENNReal.ofReal_mul hc, ENNReal.ofReal_pow hB,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold c; positivity)] at h
  simp_rw [ei]
  rw [Finset.prod_mul_distrib]
  change (N:ℝ≥0∞) * (↑(Nat.card (histories d)) *
    ((∏ i, w i) * (‖selectedPlaneOccurrenceFactor d‖ₑ * ENNReal.ofReal t))) ≤ _
  rw [hz, ← mul_assoc (ENNReal.ofReal (rowConstant _ _ _ _ _) * _)]
  refine le_trans ?_ (mul_le_mul' h (le_refl (∏ i, w i)))
  exact le_of_eq (by ac_rfl)

theorem markedInputTuple_fibre_le (B κ A δ : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3)
    (hB : 0 ≤ B) (ha : 0 < A) (hd : 0 < δ) (hA : 32 * Real.sqrt (384 / Real.pi^2) ≤ A) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (r : ℕ) (p : Fin (r+1) → PlaneInputIndex),
      (∑' d : (inputTuple (out := out) col r) ⁻¹' {p},
        shapeMajorant B κ j v col d.val.val) ≤
      C * ENNReal.ofReal B ^ r * ∏ i, markedInputActivity m κ A δ j v (p i) := by
  refine ⟨ENNReal.ofReal (rowConstant ((2^j : ℝ)⁻¹) δ n m
    (ordinaryJetOrder (selectedPlaneDirections ∘ out))), ENNReal.ofReal_lt_top, ?_⟩
  intro r p
  let X := (inputTuple (out := out) col r) ⁻¹' {p}
  let M (x : X) := shapeMajorant B κ j v col x.val.val
  obtain ⟨hX,hN⟩ := fibreSize (out := out) col r p
  let _ := Fintype.ofFinite X
  rcases isEmpty_or_nonempty X with h|h
  · simp
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ M Finset.univ_nonempty
  rw [tsum_fintype]
  refine (Finset.sum_le_card_nsmul _ M (M x) hx).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rcases x with ⟨⟨d,rfl⟩,hp⟩
  change inputTuple (out := out) col d.r ⟨d,rfl⟩ = p at hp
  subst p
  exact markedShapePayment B κ A δ j v col hB ha hd hA d _ hN

/-- The engineering, field-degree and source-degree price of one
receiving word, applied to a bound common to both geometries. -/
@[expose] noncomputable def packet9MarkedEnvelopeActivity (cap : ℕ) (A δ : ℝ) (j : ℕ)
    (M : PlaneInputIndex → ℝ≥0∞) : PlaneInputIndex → ℝ≥0∞ :=
  fun ⟨f,m,β,c⟩ =>
    let R := ((2 : ℝ)^j)⁻¹
    let K := ∑ i, (selectedPlaneDirections (β i)).length
    if Even f ∧ 0 < f ∧ m ≤ cap then
      ENNReal.ofReal ((A * Real.sqrt R)^f * R^(K+m) / R^2 * δ^m / m.factorial) *
        M ⟨f,m,β,c⟩
    else 0

/-- Each compatible Wick history has this bound when its incoming word
masses are bounded by (M). The count of histories is charged only when
summing over their labels. -/
@[expose] noncomputable def packet9MarkedOccurrenceEnvelope (B : ℝ) (j : ℕ)
    (M : PlaneInputIndex → ℝ≥0∞) {m : ℕ} (col : Fin m → Fin 3)
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) : ℝ≥0∞ :=
  let R := ((2 : ℝ)^j)⁻¹
  let ord (p : Σ i, Fin (d.fields i)) := (selectedPlaneDirections (d.legs p.1 p.2)).length
  let K := (∑ k, ord (d.pick (.inl k))) + ∑ k, ord (d.pick (.inr (.inl k)))
  (∏ i, M (inputTuple col d.r ⟨d,rfl⟩ i)) *
    (‖selectedPlaneOccurrenceFactor d‖ₑ *
      ENNReal.ofReal ((B/R)^d.r * ((384/Real.pi^2)*R)^(d.q-d.r) * (2*R)^K))

/-- A single small activity envelope over receiving words gives a
summable envelope over the actual marked occurrence labels at fixed chirality. This
counting step uses the same (M) at every position of an input tuple. -/
theorem packet9MarkedOccurrenceEnvelope_tsum_lt_top
    {m : ℕ} (B A δ : ℝ) (j : ℕ) (M : PlaneInputIndex → ℝ≥0∞)
    (hB : 0 ≤ B) (hA : 0 < A) (hδ : 0 < δ)
    (hA' : 32 * Real.sqrt (384 / Real.pi^2) ≤ A)
    (hM : ∀ p, M p ≠ ⊤)
    (hE : (∑' p, packet9MarkedEnvelopeActivity m A δ j M p) < ⊤)
    (hSmall : ENNReal.ofReal B * (∑' p, packet9MarkedEnvelopeActivity m A δ j M p) < 1) :
    (∑' o : (Fin m → Fin 3) ×
        (Σ d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg),
          JetKernelOneStepWickHistories (selectedPlaneOccurrenceFamily d).blackVertex
            (selectedPlaneOccurrenceFamily d).whiteVertex),
      packet9MarkedOccurrenceEnvelope B j M o.1 o.2.1) < ⊤ := by
  classical
  -- A Dirac measure with the given mass evaluates the existing counting
  -- inequality on the numerical weights of this envelope.
  let V : SelectedPlaneWords := fun f m β c =>
    VectorMeasure.dirac 0 (M ⟨f,m,β,c⟩).toReal
  let R := ((2 : ℝ)^j)⁻¹
  have hmass (f m : ℕ) (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3) (hf : 0 < f) :
      (∫⁻ y, referencePlanar_steinerWeight 0 (R • y) ∂(V f m β c).variation) =
        M ⟨f,m,β,c⟩ := by
    letI : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0,hf⟩⟩
    change (∫⁻ y, referencePlanar_steinerWeight 0 (R • y) ∂
      (VectorMeasure.dirac (0 : Pos f m) ((M ⟨f,m,β,c⟩).toReal : ℂ)).variation) = _
    rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac, smul_zero]
    have hW : referencePlanar_steinerWeight 0 (0 : Pos f m) = 1 :=
      steinerWeight_zero_positions 0
    rw [hW, smul_eq_mul, mul_one, ← ofReal_norm,
      Complex.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hM _)]
  have hAct (p : PlaneInputIndex) : markedInputActivity m 0 A δ j V p = packet9MarkedEnvelopeActivity m A δ j M p := by
    rcases p with ⟨f,l,β,c⟩
    unfold markedInputActivity packet9MarkedEnvelopeActivity
    dsimp only
    split_ifs with h
    · rw [hmass f l β c h.2.1]
    · rfl
  have hShape (col : Fin m → Fin 3)
      (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
      (∑' _ : histories d, packet9MarkedOccurrenceEnvelope B j M col d) =
        shapeMajorant B 0 j V col d := by
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    have hp : (∏ i, M (inputTuple col d.r ⟨d,rfl⟩ i)) =
        ∏ i, ∫⁻ y, referencePlanar_steinerWeight 0 (R • y)
          ∂(selectedPlaneVertexInput d V col i).variation := by
      apply Finset.prod_congr rfl
      intro i _
      exact (hmass (d.fields i) (d.sources i) (d.legs i)
        (fun a => col (d.sourceSlots.symm ⟨i,a⟩)) (d.fields_positive i)).symm
    unfold packet9MarkedOccurrenceEnvelope shapeMajorant
    dsimp only
    rw [hp]
  have hColour (col : Fin m → Fin 3) :
      (∑' o : Σ d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg), histories d,
        packet9MarkedOccurrenceEnvelope B j M col o.1) < ⊤ := by
    obtain ⟨C,hC,hF⟩ := markedInputTuple_fibre_le B 0 A δ j V (fun i : Fin 0 => i.elim0)
      col hB hA hδ hA'
    let e := markedInputActivity m 0 A δ j V
    have he : (∑' p, e p) < ⊤ := by simpa only [e, hAct] using hE
    have ht : ENNReal.ofReal B * (∑' p, e p) < 1 := by
      simpa only [e, hAct] using hSmall
    have hGeo (r : ℕ) :
        (∑' d : {d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) // d.r = r},
          shapeMajorant B 0 j V col d.val) ≤
          (C * ∑' p, e p) * (ENNReal.ofReal B * ∑' p, e p)^r := by
      rw [← ENNReal.tsum_fiberwise _ (inputTuple col r)]
      refine (ENNReal.tsum_le_tsum (hF r)).trans_eq ?_
      rw [ENNReal.tsum_mul_left, tsum_inputProduct_eq_prod_tsum (fun _ : Fin (r+1) => e),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ, mul_pow]
      ac_rfl
    rw [ENNReal.tsum_sigma']
    simp_rw [hShape]
    rw [← ENNReal.tsum_fiberwise _ fun d => d.r]
    refine (ENNReal.tsum_le_tsum hGeo).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC he) (tsum_geometric_lt_top.mpr ht)
  rw [ENNReal.tsum_prod', tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun col _ => hColour col

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
