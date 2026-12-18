-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteFastLine
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryDiagonalFormula
import TiltedIsing.Impl.Reference.GMT17NativeChartProductTopControl
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import TiltedIsing.Impl.Reference.GMT17PrintedMixedModes
import Mathlib.Tactic

/-! # Spatial reindexing with a fast pair and two retained packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Reindex a translated physical word with fixed charges, keeping an
arbitrary joint weight on its cell positions. In a unary contraction
this weight includes the fast line as well as both retained packets. -/
theorem printedPreparedBareSpatial_reindex {n : ℕ}
    (y : Fin (n + 1) → Position) (α : Fin (n + 1) → Fin 4)
    (B : (Fin (n + 1) → Position) → ℂ) :
    let decode (t : Position) := fun i => chartSiteCell (t + y i)
    let a (t : Position) := ∀ i, chartSiteParity (t + y i) = ((α i).val % 2 : ℕ)
    let F (t : Position) := if a t then B (decode t) else 0
    let G (x : Fin (n + 1) → Position) :=
      (∑' t : Position, if ∀ i, t + y i = chartCellSite (α i) (x i) then
        (1 : ℂ) else 0) * B x
    (∑' x, G x) = (∑' t, F t) ∧ (Summable G ↔ Summable F) := by
  classical
  intro decode a F G
  let f (t : {t // a t}) := decode t.val
  have hsite (t : {t // a t}) (i : Fin (n + 1)) :
      chartCellSite (α i) (f t i) = t.val + y i :=
    chartCellSite_siteCell (t.property i)
  have hinj : Function.Injective f := by
    intro t u h
    apply Subtype.ext
    exact add_right_cancel ((hsite t 0).symm.trans
      ((congrArg (chartCellSite (α 0)) (congrFun h 0)).trans (hsite u 0)))
  have hG (x : Fin (n + 1) → Position) (t : Position)
      (ht : ∀ i, t + y i = chartCellSite (α i) (x i)) : G x = B x := by
    change (∑' u : Position, if ∀ i, u + y i = chartCellSite (α i) (x i) then
      (1 : ℂ) else 0) * B x = B x
    rw [tsum_eq_single t, ite_eq_left ht, one_mul]
    intro u hu
    exact ite_eq_right fun h => hu (add_right_cancel ((h 0).trans (ht 0).symm))
  have hsupp : Function.support G ⊆ Set.range f := by
    intro x hx
    have ht : ∃ t : Position, ∀ i, t + y i = chartCellSite (α i) (x i) := by
      by_contra hn
      apply hx
      have h (u : Position) : ¬ ∀ i, u + y i = chartCellSite (α i) (x i) :=
        fun hu => hn ⟨u, hu⟩
      simp only [G, h, if_false, tsum_zero, zero_mul]
    obtain ⟨t, ht⟩ := ht
    refine ⟨⟨t, fun i => (congrArg chartSiteParity (ht i)).trans
      (chartCellSite_parity _ _)⟩, funext fun i => ?_⟩
    change chartSiteCell (t + y i) = x i
    rw [ht i, chartSiteCell_cellSite]
  have hf (t : {t // a t}) : G (f t) = F t.val := by
    rw [hG _ _ (fun i => (hsite t i).symm)]
    exact (ite_eq_left t.property).symm
  have hF : Function.support F ⊆ Set.range (Subtype.val : {t // a t} → Position) := by
    intro t ht
    by_cases h : a t
    · exact ⟨⟨t, h⟩, rfl⟩
    · exact False.elim (ht (ite_eq_right h))
  have hzG (u) (hu : u ∉ Set.range f) : G u = 0 :=
    Function.notMem_support.mp fun h => hu (hsupp h)
  have hzF (u) (hu : u ∉ Set.range (Subtype.val : {t // a t} → Position)) : F u = 0 :=
    Function.notMem_support.mp fun h => hu (hF h)
  constructor
  · calc
      _ = ∑' t : {t // a t}, F t.val := (hinj.tsum_eq hsupp).symm.trans (tsum_congr hf)
      _ = _ := Subtype.val_injective.tsum_eq hF
  · rw [← hinj.summable_iff hzG, ← Subtype.val_injective.summable_iff hzF]
    exact summable_congr hf

/-- The four-leg bare coefficient with the fast line and retained packet
weight still attached. Each permutation uses one physical translation
for all four occurrences, including the contracted pair. -/
theorem printedPreparedBarePlaquette_weighted_tsum_eq_of_summable (a : ℝ) (α : Fin 4 → Fin 4)
    (B : (Fin 4 → Position) → ℂ)
    (hB : ∀ σ : Equiv.Perm (Fin 4), Summable (fun t : Position =>
      B (fun i => chartSiteCell (t + plaquetteOffset (σ i))) *
        ∏ i, chartConstantSiteVector (t + plaquetteOffset (σ i)) (α i))) :
    (∑' x : Fin 4 → Position, (printedPreparedBareTerm a .plaquette).value 4
      (fun i => (α i, JetMultiIndex.zero)) x * B x) =
      BareEndpoint.plaquette.activity a *
        ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          ∑' t : Position, B (fun i => chartSiteCell (t + plaquetteOffset (σ i))) *
            ∏ i, chartConstantSiteVector (t + plaquetteOffset (σ i)) (α i) := by
  classical
  let F (σ : Equiv.Perm (Fin 4)) (t : Position) :=
    B (fun i => chartSiteCell (t + plaquetteOffset (σ i))) *
      ∏ i, chartConstantSiteVector (t + plaquetteOffset (σ i)) (α i)
  let C (x : Fin 4 → Position) := B x * ∏ i, chartCellWeight (α i) (x i)
  let G (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → Position) :=
    (∑' t : Position, if ∀ i, t + plaquetteOffset (σ i) =
      chartCellSite (α i) (x i) then (1 : ℂ) else 0) * C x
  have hG (σ : Equiv.Perm (Fin 4)) :
      (∑' x, G σ x) = (∑' t, F σ t) ∧ Summable (G σ) := by
    let p (t : Position) := ∀ i, chartSiteParity (t + plaquetteOffset (σ i)) =
      ((α i).val % 2 : ℕ)
    have h := printedPreparedBareSpatial_reindex (plaquetteOffset ∘ σ) α C
    have hF (t : Position) :
        (if p t then C (fun i => chartSiteCell (t + plaquetteOffset (σ i))) else 0) =
          F σ t := by
      by_cases ht : p t
      · rw [ite_eq_left ht]
        unfold C F
        apply congrArg (B (fun i => chartSiteCell (t + plaquetteOffset (σ i))) * ·)
        exact Finset.prod_congr rfl fun i _ => (ite_eq_left (ht i)).symm
      · rw [ite_eq_right ht]
        obtain ⟨i, hi⟩ := not_forall.mp ht
        unfold F
        have hz : chartConstantSiteVector (t + plaquetteOffset (σ i)) (α i) = 0 :=
          ite_eq_right hi
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
    change (∑' x, G σ x) = (∑' t, if p t then
      C (fun i => chartSiteCell (t + plaquetteOffset (σ i))) else 0) ∧
      (Summable (G σ) ↔ Summable (fun t => if p t then
        C (fun i => chartSiteCell (t + plaquetteOffset (σ i))) else 0)) at h
    simp only [hF] at h
    exact ⟨h.1, h.2.mpr (hB σ)⟩
  have hpoint (x : Fin 4 → Position) :
      (printedPreparedBareTerm a .plaquette).value 4 (fun i => (α i, JetMultiIndex.zero)) x * B x =
        BareEndpoint.plaquette.activity a * ∑ σ, (Equiv.Perm.sign σ : ℂ) * G σ x := by
    have hi : Function.Injective BareEndpoint.plaquette.sites := by decide
    have h : (printedPreparedBareTerm a .plaquette).value 4
        (fun i => (α i, JetMultiIndex.zero)) x =
        BareEndpoint.plaquette.activity a *
          (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
            ∑' t : Position, if ∀ i, t + plaquetteOffset (σ i) =
              chartCellSite (α i) (x i) then (1 : ℂ) else 0) *
          ∏ i, chartCellWeight (α i) (x i) :=
      printedPreparedBareTerm_eq_translatedPermutations a .plaquette hi α x
    rw [h, mul_assoc, mul_assoc, Finset.sum_mul]
    apply congrArg (BareEndpoint.plaquette.activity a * ·)
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold G C
    ring
  simp only [hpoint, tsum_mul_left]
  rw [Summable.tsum_finsetSum (fun σ _ => (hG σ).2.mul_left (Equiv.Perm.sign σ : ℂ))]
  simp only [tsum_mul_left, fun σ => (hG σ).1, F]

/-- At a single placement, summing both fast charges gives the native
line while the two retained charge packet factors stay at their
original positions. The line is oriented in the printed slot order. -/
theorem printedPreparedBare_topPair_retainedPackets (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (q : Probe j 2)
    (x y : Position) (u v t : Position) (π : Equiv.Perm (Fin 2)) :
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let L (α β : Fin 4) :=
      g (chartZeroJetSite α (chartSiteCell (x + t))) (chartZeroJetSite β (chartSiteCell (y + t))) -
        g (chartZeroJetSite β (chartSiteCell (y + t))) (chartZeroJetSite α (chartSiteCell (x + t)))
    let U (i : Fin 2) (b : Position) := preparedParentRestoredCellFieldTest D q t i (bareFieldAt b)
    (∑ α : Fin 4, ∑ β : Fin 4, chartConstantSiteVector (x + t) α *
        chartConstantSiteVector (y + t) β * L α β *
        (U (π 0) u * U (π 1) v)) =
      planeTopPhysicalLine (x - y) *
        ((chartConstantSiteVector (u + t) (q.color (π 0)) *
          packetAt (q.packet (π 0)) (u + t - chartCellSite (q.color (π 0)) 0)) *
        (chartConstantSiteVector (v + t) (q.color (π 1)) *
          packetAt (q.packet (π 1)) (v + t - chartCellSite (q.color (π 1)) 0))) := by
  intro g L U
  simp only [← Finset.sum_mul]
  have hline := printedPreparedBare_topFastLine_eq D (x + t) (y + t)
  change (∑ α : Fin 4, ∑ β : Fin 4, chartConstantSiteVector (x + t) α *
    chartConstantSiteVector (y + t) β * L α β) = _ at hline
  rw [hline, add_sub_add_right_eq_sub]
  simp only [U, printedPreparedBareField_chargePacket D hj]

/-- Move one bare pair to the original physical sites under a pointwise
line bound. The two translated retained packets give anchor summability. -/
theorem printedPreparedBarePlaquette_pair_tsum_eq_of_bound
    (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j) (a : ℝ) (q : Probe j 2) (α β : Fin 4)
    (g : (JetLeg × Position) → (JetLeg × Position) → ℂ)
    (M : ℝ) (hg : ∀ x y : Position,
      ‖g (chartZeroJetSite α x) (chartZeroJetSite β y)‖ ≤ M) :
    let lab : Fin 4 → Fin 4 := ![α, β, q.color 0, q.color 1]
    let V (i : Fin 2) (x : Position) :=
      (preparedParentCellPacket D (q.packet i) (q.color i)).value (jetShellSite x)
    let C (i : Fin 2) (x : Position) :=
      chartConstantSiteVector x (q.color i) *
        packetAt (q.packet i) (x - chartCellSite (q.color i) 0)
    (∑' x : Fin 4 → Position, (printedPreparedBareTerm a .plaquette).value 4
        (fun i => (lab i, JetMultiIndex.zero)) x *
      (g (chartZeroJetSite α (x 0)) (chartZeroJetSite β (x 1)) * (V 0 (x 2) * V 1 (x 3)))) =
      BareEndpoint.plaquette.activity a *
        ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          ∑' t : Position,
            let y (i : Fin 4) := t + plaquetteOffset (σ i)
            chartConstantSiteVector (y 0) α * chartConstantSiteVector (y 1) β *
              g (chartZeroJetSite α (chartSiteCell (y 0))) (chartZeroJetSite β (chartSiteCell (y 1))) *
              (C 0 (y 2) * C 1 (y 3)) := by
  intro lab V C
  let B (x : Fin 4 → Position) :=
    g (chartZeroJetSite α (x 0)) (chartZeroJetSite β (x 1)) * (V 0 (x 2) * V 1 (x 3))
  let y (σ : Equiv.Perm (Fin 4)) (t : Position) (i : Fin 4) :=
    t + plaquetteOffset (σ i)
  let F (σ : Equiv.Perm (Fin 4)) (t : Position) :=
    chartConstantSiteVector (y σ t 0) α * chartConstantSiteVector (y σ t 1) β *
      g (chartZeroJetSite α (chartSiteCell (y σ t 0))) (chartZeroJetSite β (chartSiteCell (y σ t 1))) *
      (C 0 (y σ t 2) * C 1 (y σ t 3))
  have hpacket (i : Fin 2) (x : Position) :
      chartConstantSiteVector x (q.color i) * V i (chartSiteCell x) = C i x := by
    by_cases h : chartSiteParity x = ((q.color i).val % 2 : ℕ)
    · have h := chartCellSite_siteCell h
      dsimp only [V, C]
      rw [bareCellPacket_at_site D hj, h]
    · have hz : chartConstantSiteVector x (q.color i) = 0 := ite_eq_right h
      simp only [C, hz, zero_mul]
  have hF (σ : Equiv.Perm (Fin 4)) (t : Position) :
      B (fun i => chartSiteCell (y σ t i)) * ∏ i, chartConstantSiteVector (y σ t i) (lab i) =
      F σ t := by
    rw [Fin.prod_univ_four]
    have h₀ : lab 0 = α := rfl
    have h₁ : lab 1 = β := rfl
    have h₂ : lab 2 = q.color 0 := rfl
    have h₃ : lab 3 = q.color 1 := rfl
    simp only [B, F, h₀, h₁, h₂, h₃]
    rw [← hpacket 0, ← hpacket 1]
    ring
  have hs (σ : Equiv.Perm (Fin 4)) : Summable (F σ) := by
    let r : Fin 2 → Position := ![plaquetteOffset (σ 2), plaquetteOffset (σ 3)]
    let P (t : Position) := ‖C 0 (y σ t 2) * C 1 (y σ t 3)‖
    have hM : Summable P := by
      simpa [P, C, y, r, Fin.prod_univ_two] using bareTranslatedPacket_summable q r
    have hDom (t : Position) : ‖F σ t‖ ≤ M * P t := by
      rw [show ‖F σ t‖ = (‖chartConstantSiteVector (y σ t 0) α‖ *
          ‖chartConstantSiteVector (y σ t 1) β‖) *
          ‖g (chartZeroJetSite α (chartSiteCell (y σ t 0)))
            (chartZeroJetSite β (chartSiteCell (y σ t 1)))‖ * P t by
        simp only [F, P, norm_mul]]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hnorm : ‖chartConstantSiteVector (y σ t 0) α‖ *
          ‖chartConstantSiteVector (y σ t 1) β‖ ≤ 1 := by
        calc
          _ ≤ 1 * ‖chartConstantSiteVector (y σ t 1) β‖ :=
            mul_le_mul_of_nonneg_right (chartConstantSiteVector_norm_le _ _) (norm_nonneg _)
          _ ≤ 1 := by simpa only [one_mul] using chartConstantSiteVector_norm_le (y σ t 1) β
      exact (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans (hg _ _)
    exact ((hM.mul_left M).of_nonneg_of_le
      (fun t => norm_nonneg (F σ t)) hDom).of_norm
  have H := printedPreparedBarePlaquette_weighted_tsum_eq_of_summable a lab B (fun σ =>
    (hs σ).congr fun t => (hF σ t).symm)
  simpa only [B, y, hF] using H

/-- The signed spatial sum for one black–white line of the actual top
pairing with two retained packets. The positive majorant is the
product of the two translated packets times the top Gram bound. -/
theorem printedPreparedBarePlaquette_pair_tsum_eq
    (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j) (a : ℝ) (q : Probe j 2) (α β : Fin 4) :
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let lab : Fin 4 → Fin 4 := ![α, β, q.color 0, q.color 1]
    let V (i : Fin 2) (x : Position) :=
      (preparedParentCellPacket D (q.packet i) (q.color i)).value (jetShellSite x)
    let C (i : Fin 2) (x : Position) :=
      chartConstantSiteVector x (q.color i) *
        packetAt (q.packet i) (x - chartCellSite (q.color i) 0)
    (∑' x : Fin 4 → Position, (printedPreparedBareTerm a .plaquette).value 4
        (fun i => (lab i, JetMultiIndex.zero)) x *
      (g (chartZeroJetSite α (x 0)) (chartZeroJetSite β (x 1)) * (V 0 (x 2) * V 1 (x 3)))) =
      BareEndpoint.plaquette.activity a *
        ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          ∑' t : Position,
            let y (i : Fin 4) := t + plaquetteOffset (σ i)
            chartConstantSiteVector (y 0) α * chartConstantSiteVector (y 1) β *
              g (chartZeroJetSite α (chartSiteCell (y 0))) (chartZeroJetSite β (chartSiteCell (y 1))) *
              (C 0 (y 2) * C 1 (y 3)) := by
  intro g lab V C
  obtain ⟨κ, c₁, cΓ, _, _, _, hG⟩ := chartTwoStartUnit_productTopShellControl D
  obtain ⟨G⟩ := hG 0
  letI gramNormedGroup := G.normedGroup
  letI gramInnerSpace := G.innerSpace
  let c := Real.sqrt (cΓ * infraredScale D 0)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hg (x z : Position) : ‖g (chartZeroJetSite α x) (chartZeroJetSite β z)‖ ≤ c * c := by
    change ‖((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
      (chartZeroJetSite α x) (chartZeroJetSite β z)‖ ≤ c * c
    rw [G.gram]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) hc)
    · simpa [c, chartZeroJetSite, JetMultiIndex.order, JetMultiIndex.zero] using
        G.left_bound (chartZeroJetSite α x)
    · simpa [c, chartZeroJetSite, JetMultiIndex.order, JetMultiIndex.zero] using
        G.right_bound (chartZeroJetSite β z)
  exact printedPreparedBarePlaquette_pair_tsum_eq_of_bound D hj a q α β g (c * c) hg

private theorem fieldJet_eval_of_wave (L : PlaneField →ₗ[ℂ] ℂ)
    (p : Momentum) (c : ℂ) (γ : Fin 4)
    (hL : ∀ x : Position, L (planeFieldAt (x, γ)) = c * positionCharacter p x)
    (x y : Position) :
    L (planeFieldJet x y γ) =
      c * positionCharacter p x *
        (1 + ((y - x).1 : ℂ) * (positionCharacter p e₁ - positionCharacter (-p) e₁) / 2 +
          ((y - x).2 : ℂ) * (positionCharacter p e₂ - positionCharacter (-p) e₂) / 2) := by
  simp only [planeFieldJet, planeFieldGradient, planeFieldDifference, map_add, map_sub, map_smul,
    smul_eq_mul, hL, positionCharacter_add, char_sub_position]
  ring

/-- Moving the printed subtraction to the other original slot gives
the same oriented conserving quadratic test. The proof keeps the white
offset and the two physical sine gradients at the receiving scale. -/
theorem preparedParentPrintedQuadraticWord_subtraction_reverse
    (w : Fin 2) (x y : Position) (γ δ : Fin 4) (q : Momentum) :
    let c := chartMajoranaInverseEntry γ (jetBlackLabel w) *
      chartMajoranaInverseEntry δ (jetWhiteLabel w)
    let r := y - x
    let W (α : Fin 4) : PlaneField →ₗ[ℂ] ℂ :=
      Finsupp.linearCombination ℂ fun v : Leg =>
        chartNativeSlowWave (fun _ => q) v.1 v.2 α
    W (jetBlackLabel w) (planeFieldJet y x γ) * W (jetWhiteLabel w) (planeFieldAt (y, δ)) =
      preparedParentPrintedQuadraticLocal c
        (Complex.I * c * (1 - (r.1 : ℂ) - (r.2 : ℂ)) / 2)
        (Complex.I * c * (1 - (r.1 : ℂ) + (r.2 : ℂ)) / 2) q := by
  intro c r W
  let p := chartCellMomentum q
  let B := chartMajoranaInverseEntry γ (jetBlackLabel w)
  let A := chartMajoranaInverseEntry δ (jetWhiteLabel w) * positionCharacter p e₁
  have hB (z : Position) : W (jetBlackLabel w) (planeFieldAt (z, γ)) =
      B * positionCharacter p z := by
    have hs : jetLabelSign (jetBlackLabel w) = 1 := by fin_cases w <;> rfl
    have h₀ : chartCellSite (jetBlackLabel w) 0 = 0 := by fin_cases w <;> rfl
    simp [B, W, planeFieldAt, chartNativeSlowWave, chartSignedPhysicalMomentum, p, hs, h₀]
  have hA (z : Position) : W (jetWhiteLabel w) (planeFieldAt (z, δ)) =
      A * positionCharacter (-p) z := by
    have hs : jetLabelSign (jetWhiteLabel w) = -1 := by fin_cases w <;> rfl
    have h₁ : chartCellSite (jetWhiteLabel w) 0 = e₁ := by fin_cases w <;> rfl
    simp [A, W, planeFieldAt, chartNativeSlowWave, chartSignedPhysicalMomentum,
      p, hs, h₁, char_sub_position]
    ring
  have h := preparedParentPrintedQuadraticWord_subtraction w x y γ δ q
  change W (jetBlackLabel w) (planeFieldAt (x, γ)) * W (jetWhiteLabel w) (planeFieldJet x y δ) = _ at h
  rw [← h, fieldJet_eval_of_wave _ _ _ _ hB, fieldJet_eval_of_wave _ _ _ _ hA, hA, hB]
  rw [show x - y = -(y - x) by abel]
  simp only [neg_neg, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  rw [show B * positionCharacter p y *
      (1 + -((y - x).1 : ℂ) * (positionCharacter p e₁ - positionCharacter (-p) e₁) / 2 +
        -((y - x).2 : ℂ) * (positionCharacter p e₂ - positionCharacter (-p) e₂) / 2) *
        (A * positionCharacter (-p) y) =
      (positionCharacter p y * positionCharacter (-p) y) * (B * A *
        (1 + ((y - x).1 : ℂ) * (positionCharacter (-p) e₁ - positionCharacter p e₁) / 2 +
          ((y - x).2 : ℂ) * (positionCharacter (-p) e₂ - positionCharacter p e₂) / 2)) by ring]
  rw [char_pair, one_mul]
  conv_rhs =>
    rw [show B * positionCharacter p x *
        (A * positionCharacter (-p) x *
          (1 + ((y - x).1 : ℂ) * (positionCharacter (-p) e₁ - positionCharacter p e₁) / 2 +
            ((y - x).2 : ℂ) * (positionCharacter (-p) e₂ - positionCharacter p e₂) / 2)) =
      (positionCharacter p x * positionCharacter (-p) x) * (B * A *
        (1 + ((y - x).1 : ℂ) * (positionCharacter (-p) e₁ - positionCharacter p e₁) / 2 +
          ((y - x).2 : ℂ) * (positionCharacter (-p) e₂ - positionCharacter p e₂) / 2)) by ring]
    rw [char_pair, one_mul]

private theorem signedOnePair_oriented_eq_half_skew
    (A R : Fin 4 → Fin 4 → ℂ) :
    (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
      (A (σ 0) (σ 1) * R (σ 2) (σ 3))) =
      (1 / 2 : ℂ) * ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
        ((A (σ 0) (σ 1) - A (σ 1) (σ 0)) * R (σ 2) (σ 3)) := by
  let τ := Equiv.swap (0 : Fin 4) 1
  let F (σ : Equiv.Perm (Fin 4)) :=
    (Equiv.Perm.sign σ : ℂ) * (A (σ 0) (σ 1) * R (σ 2) (σ 3))
  let H (σ : Equiv.Perm (Fin 4)) :=
    (Equiv.Perm.sign σ : ℂ) * (A (σ 1) (σ 0) * R (σ 2) (σ 3))
  have hτ : τ.sign = -1 := Equiv.Perm.sign_swap (by decide)
  have hs (σ : Equiv.Perm (Fin 4)) : F (σ * τ) = -H σ := by
    have h₀ : τ 0 = 1 := by simp [τ]
    have h₁ : τ 1 = 0 := by simp [τ]
    have h₂ : τ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have h₃ : τ 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    simp only [F, H, Equiv.Perm.mul_apply, Equiv.Perm.sign_mul, hτ, h₀, h₁, h₂, h₃,
      Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
    ring
  have Hsum : (∑ σ, F σ) = -(∑ σ, H σ) := by
    have hh := Equiv.sum_comp (Equiv.mulRight τ) F
    simpa only [Equiv.coe_mulRight, hs, Finset.sum_neg_distrib] using hh.symm
  change (∑ σ, F σ) = _
  simp_rw [sub_mul, mul_sub]
  change (∑ σ, F σ) = (1 / 2 : ℂ) * ∑ σ, (F σ - H σ)
  rw [Finset.sum_sub_distrib, Hsum]
  ring

/-- In the permutation sum of the one-pair plaquette row, the
black-to-white pairing can be replaced by the physical signed line.
The two orders of the fast pair supply the explicit factor one half.
The retained packets are held fixed in this exchange. -/
theorem printedPreparedBarePlaquette_pair_sum_at_anchor
    (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j) (q : Probe j 2) (t : Position) :
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let x (i : Fin 4) := plaquetteOffset i + t
    let C (i : Fin 2) (u : Position) :=
      chartConstantSiteVector u (q.color i) *
        packetAt (q.packet i) (u - chartCellSite (q.color i) 0)
    (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
      ((∑ α : Fin 4, ∑ β : Fin 4,
        chartConstantSiteVector (x (σ 0)) α * chartConstantSiteVector (x (σ 1)) β *
          g (chartZeroJetSite α (chartSiteCell (x (σ 0))))
            (chartZeroJetSite β (chartSiteCell (x (σ 1))))) *
        (C 0 (x (σ 2)) * C 1 (x (σ 3))))) =
      (1 / 2 : ℂ) * ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
        (planeTopPhysicalLine (plaquetteOffset (σ 0) - plaquetteOffset (σ 1)) *
          (C 0 (x (σ 2)) * C 1 (x (σ 3)))) := by
  intro g x C
  let A (u v : Fin 4) := ∑ α : Fin 4, ∑ β : Fin 4,
    chartConstantSiteVector (x u) α * chartConstantSiteVector (x v) β *
      g (chartZeroJetSite α (chartSiteCell (x u))) (chartZeroJetSite β (chartSiteCell (x v)))
  let R (u v : Fin 4) := C 0 (x u) * C 1 (x v)
  change (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
    (A (σ 0) (σ 1) * R (σ 2) (σ 3))) = _
  rw [signedOnePair_oriented_eq_half_skew A R]
  apply congrArg ((1 / 2 : ℂ) * ·)
  refine Finset.sum_congr rfl fun σ _ => congrArg ((Equiv.Perm.sign σ : ℂ) * ·) ?_
  let u := σ 0
  let v := σ 1
  let a (i : Fin 4) := chartConstantSiteVector (x u) i
  let b (i : Fin 4) := chartConstantSiteVector (x v) i
  let G (α β : Fin 4) :=
    g (chartZeroJetSite α (chartSiteCell (x u))) (chartZeroJetSite β (chartSiteCell (x v)))
  let G' (α β : Fin 4) :=
    g (chartZeroJetSite β (chartSiteCell (x v))) (chartZeroJetSite α (chartSiteCell (x u)))
  have hA : A u v - A v u = ∑ α : Fin 4, ∑ β : Fin 4, a α * b β * (G α β - G' α β) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    apply congrArg (A u v - ·)
    change (∑ β : Fin 4, ∑ α : Fin 4, b β * a α * G' α β) = _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have hs := printedPreparedBare_topPair_retainedPackets D hj q
    (plaquetteOffset u) (plaquetteOffset v) (plaquetteOffset (σ 2)) (plaquetteOffset (σ 3)) t 1
  simp only [Equiv.Perm.one_apply, printedPreparedBareField_chargePacket D hj] at hs
  change (∑ α : Fin 4, ∑ β : Fin 4, a α * b β * (G α β - G' α β) * R (σ 2) (σ 3)) =
    planeTopPhysicalLine (plaquetteOffset u - plaquetteOffset v) * R (σ 2) (σ 3) at hs
  rw [hA]
  simp only [← Finset.sum_mul] at hs
  exact hs

private theorem quadraticRemainder_diagonal_eq_relative
    (w : Fin 2 → Leg) (c : Fin 4) (p : Momentum) :
    wordSymbol (quadraticRemainderWord w) (fun _ => c) ![-p, p] =
      if (w 0).2 = c ∧ (w 1).2 = c then diagonalRemainderWave p ((w 1).1 - (w 0).1) else 0 := by
  simp only [wordSymbol, Matrix.det_fin_two, Matrix.of_apply, quadraticRemainderWord,
    Matrix.cons_val_zero, Matrix.cons_val_one, planeFieldQuadraticRemainder, map_sub]
  rw [show w 0 = ((w 0).1, (w 0).2) by rfl, show w 1 = ((w 1).1, (w 1).2) by rfl]
  simp only [fieldSymbol_jet_eq]
  have h (k : Momentum) (b : Leg) : fieldSymbol c k (planeFieldAt b) =
      if b.2 = c then positionCharacter (-k) b.1 else 0 := by
    simp [fieldSymbol, planeFieldAt, Finsupp.linearCombination]
  simp only [h, neg_neg]
  by_cases h₀ : (w 0).2 = c <;> by_cases h₁ : (w 1).2 = c <;>
    simp only [h₀, h₁, ite_true, ite_false, and_true, and_false,
      zero_mul, mul_zero, sub_zero, sub_self]
  unfold diagonalRemainderWave diagonalWave
  simp only [char_sub_position, neg_neg]
  have hX := char_pair p (w 0).1
  linear_combination -(((w 1).1 - (w 0).1).1 * (positionCharacter (-p) e₁ - positionCharacter p e₁) +
    ((w 1).1 - (w 0).1).2 * (positionCharacter (-p) e₂ - positionCharacter p e₂)) * hX

private theorem diagonalRemainderWave_zero_of_unit_displacement
    (p : Momentum) (r : Position) (hr : r = e₁ ∨ r = -e₁ ∨ r = e₂ ∨ r = -e₂) :
    diagonalRemainderWave p r = 0 := by
  have hneg (x : Position) : diagonalWave p (-x) = -(diagonalWave p x) := by
    simp only [diagonalWave, char_neg_position, neg_neg, neg_sub]
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [diagonalRemainderWave, hneg] <;> norm_num [e₁, e₂]

/-- The printed quadratic remainder of a nearest-neighbour word is
zero on the whole inner conserving test. Mixed native colours vanish
by the packet support, and the diagonal sine subtraction is exact at
each of the four unit displacements. -/
theorem printedPrepared_quadraticRemainder_pairing_zero_of_unit_displacement
    (j : ℕ) (q : Probe (j + 1) 2) (w : Fin 2 → Leg)
    (hr : let r := (w 1).1 - (w 0).1
      r = e₁ ∨ r = -e₁ ∨ r = e₂ ∨ r = -e₂) :
    torusPairing q (wordSymbol (quadraticRemainderWord w) q.color) = 0 := by
  by_cases hc : q.color 0 = q.color 1
  swap
  · exact mixed_inner_torusPairing_zero j q hc _
  let c := q.color 0
  have hcolor : q.color = fun _ => c := by
    funext i
    fin_cases i
    · rfl
    · exact hc.symm
  have hdiag (c' : Fin 4) : ∃ m : ℤ × ℤ, fermiPoint c' + fermiPoint c' = momentumShift m := by
    fin_cases c'
    · exact ⟨0, by simp [fermiPoint, momentumShift]⟩
    · exact ⟨(1, 0), by apply Prod.ext <;> simp [fermiPoint, momentumShift] <;> ring⟩
    · exact ⟨(1, 1), by apply Prod.ext <;> simp [fermiPoint, momentumShift] <;> ring⟩
    · exact ⟨(0, 1), by apply Prod.ext <;> simp [fermiPoint, momentumShift] <;> ring⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ × ℤ, (∑ i : Fin 2, fermiPoint (q.color i)) = momentumShift m := by
    rw [hcolor, Fin.sum_univ_two]
    exact hdiag c
  unfold torusPairing
  have h (p : FreeMomenta 1) :
      wordSymbol (quadraticRemainderWord w) q.color (torusConservingMomenta q.color p) *
        ∏ i, (q.packet i).density (torusConservingMomenta q.color p i) = 0 := by
    by_cases hp : p 0 ∈ allowedModes (j + 1)
    · obtain ⟨h₁, h₂⟩ := inner_allowedModes_abs_lt j hp
      have hz : (conservingMomenta p) 0 ∈ centralCell := by
        change -(∑ i, p i) ∈ centralCell
        rw [Fin.sum_univ_one]
        exact ⟨⟨by dsimp; linarith [(abs_lt.mp h₁).2, Real.pi_pos],
            by dsimp; linarith [(abs_lt.mp h₁).1, Real.pi_pos]⟩,
          ⟨by dsimp; linarith [(abs_lt.mp h₂).2, Real.pi_pos],
            by dsimp; linarith [(abs_lt.mp h₂).1, Real.pi_pos]⟩⟩
      have htuple : conservingMomenta p = ![-p 0, p 0] := by
        funext i
        fin_cases i <;> simp [conservingMomenta]
      rw [torusConservingMomenta_eq_of_mem hm hz, htuple]
      have hSym : wordSymbol (quadraticRemainderWord w) q.color ![-p 0, p 0] = 0 := by
        rw [hcolor, quadraticRemainder_diagonal_eq_relative,
          diagonalRemainderWave_zero_of_unit_displacement _ _ hr]
        simp
      simp only [hSym, zero_mul]
    · have hz : (q.packet 1).density (p 0) = 0 := by
        by_contra h
        exact hp ((q.packet 1).supported h)
      rw [Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 2)) hz, mul_zero]
  simp only [h, MeasureTheory.integral_zero, mul_zero]

/-- On a placed one-pair plaquette word, the original fast line and
the prepared retained test have zero product. Either the fast
displacement has even checkerboard parity, or the retained sites are
neighbours with exact printed sine subtraction. -/
theorem printedPreparedBarePlaquette_placedPair_remainder_zero
    (j : ℕ) (q : Probe (j + 1) 2) (σ : Equiv.Perm (Fin 4))
    (t : Position) (γ : Fin 2 → Fin 4) :
    let x (i : Fin 4) := t + plaquetteOffset (σ i)
    let w : Fin 2 → Leg := ![(x 2, γ 0), (x 3, γ 1)]
    planeTopPhysicalLine (x 0 - x 1) *
      torusPairing q (wordSymbol (quadraticRemainderWord w) q.color) = 0 := by
  intro x w
  let adjacentOrFastEven (f : Equiv.Perm (Fin 4)) : Prop :=
    let a := plaquetteOffset (f 0) - plaquetteOffset (f 1)
    let r := plaquetteOffset (f 3) - plaquetteOffset (f 2)
    a.1 % 2 = a.2 % 2 ∨ r = e₁ ∨ r = -e₁ ∨ r = e₂ ∨ r = -e₂
  have h := (show ∀ f, adjacentOrFastEven f by decide) σ
  have hFast : x 0 - x 1 = plaquetteOffset (σ 0) - plaquetteOffset (σ 1) := by
    dsimp [x, w]
    abel
  have hSlow : (w 1).1 - (w 0).1 = plaquetteOffset (σ 3) - plaquetteOffset (σ 2) := by
    dsimp [x, w]
    abel
  change (plaquetteOffset (σ 0) - plaquetteOffset (σ 1)).1 % 2 =
      (plaquetteOffset (σ 0) - plaquetteOffset (σ 1)).2 % 2 ∨
    _ at h
  rw [← hFast, ← hSlow] at h
  rcases h with h | h
  · have hz : planeTopPhysicalLine (x 0 - x 1) = 0 := by
      rw [planeTopPhysicalLine_eq_chiral_pair]
      split_ifs <;> first | rfl | omega
    rw [hz, zero_mul]
  · rw [printedPrepared_quadraticRemainder_pairing_zero_of_unit_displacement j q w h, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
