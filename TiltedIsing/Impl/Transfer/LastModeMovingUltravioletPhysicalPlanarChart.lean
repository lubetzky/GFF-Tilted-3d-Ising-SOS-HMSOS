-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalRegularFibre
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectionMass
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkRegularError
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletUnbalancedRows
import Mathlib.Tactic

/-! # The full planar image in the original physical shell chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal

private theorem physicalPlanar_weight_norm
    {T : RGTorusShape} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k : ℕ} (b : Fin k → Bool)
    (hbal : (Finset.univ.filter (fun j => b j = true)).card =
      (Finset.univ.filter (fun j => b j = false)).card) :
    let Λ := torusFirstStepModePeriodLattice T
    let v : ℂ := Fintype.card (HexCoord ⧸ Λ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let fourier := lastModeFourierNormalization T
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let weight (b : Bool) := if b then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    (∏ j, ‖weight (b j)‖) = |r|⁻¹ ^ k := by
  intro Λ v nsite fourier rB rW weight
  have hv : v = nsite := congrArg (fun n : ℕ => (n : ℂ))
    (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv).symm
  have hn : nsite ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hf : fourier ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have hd := (Real.sqrt_pos_of_pos cut.cutoff.d.2).ne'
  have hr : (rB : ℂ) * (rW : ℂ) = (r : ℂ) * (r : ℂ) := by
    exact_mod_cast (show rB * rW = r * r by dsimp only [rB, rW]; field_simp)
  have hweights : weight true * weight false =
      torusFirstStepModeGauge y * ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) := by
    simp only [weight, ite_true, Bool.false_eq_true, ite_false, hv]
    calc
      _ = (nsite * nsite⁻¹) * (fourier * fourier⁻¹) * (nsite⁻¹ * nsite) *
          (torusFirstStepModeGauge y * ((rB : ℂ)⁻¹ * (rW : ℂ)⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hn, mul_inv_cancel₀ hf, inv_mul_cancel₀ hn,
        one_mul, one_mul, one_mul, ← mul_inv, hr, mul_inv]
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hnorm : ‖weight true‖ * ‖weight false‖ = |r|⁻¹ * |r|⁻¹ := by
    rw [← norm_mul, hweights]
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, hg, one_mul]
  have hnot (j : Fin k) : ¬ b j = true ↔ b j = false := by cases b j <;> simp
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => b j = true)]
  simp only [hnot]
  have ht : (∏ j ∈ Finset.univ.filter (fun j => b j = true), ‖weight (b j)‖) =
      ‖weight true‖ ^ (Finset.univ.filter (fun j => b j = true)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => congrArg (fun x => ‖weight x‖) (Finset.mem_filter.mp hj).2
  have hw : (∏ j ∈ Finset.univ.filter (fun j => b j = false), ‖weight (b j)‖) =
      ‖weight false‖ ^ (Finset.univ.filter (fun j => b j = false)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => congrArg (fun x => ‖weight x‖) (Finset.mem_filter.mp hj).2
  have hcard : (Finset.univ.filter (fun j => b j = true)).card +
      (Finset.univ.filter (fun j => b j = false)).card = k := by
    simpa only [hnot, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (fun j => b j = true)
  rw [ht, hw, ← hbal, ← mul_pow, hnorm, mul_pow, ← pow_add]
  rw [← hbal] at hcard
  rw [hcard]

/-- Periodize the planar coefficient in the original physical chart. The
physical bulk image is already summed over lattice translates. The leg
weights express it in the first-step Fourier normalization (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def lastMode_ultravioletPhysicalPlanarRows [LinearOrder FieldOccurrence]
    (T : RGTorusShape) (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (r : ℝ) (p₀ : Fin 2 → ℝ × ℝ) (K : Finset FieldOccurrence → ℂ) :
    FiniteVolumeJetRows (torusFirstStepModePeriodLattice T) := fun n α x =>
  let Γ := rgPeriodLattice T.basis
  let Λ := torusFirstStepModePeriodLattice T
  let τ := finiteVolumeBBFFlavorTwist p₀ (torusFirstStepOrientationCharacter y)⁻¹
  let v : ℂ := Fintype.card (HexCoord ⧸ Λ)
  let nsite : ℂ := Fintype.card (HexCoord ⧸ Γ)
  let fourier := lastModeFourierNormalization T
  let rB := r / Real.sqrt cut.cutoff.d.1
  let rW := r * Real.sqrt cut.cutoff.d.1
  let weight (b : Bool) := if b then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
    else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
  let q : TorusFirstStepImageRow Γ n :=
    (fun j => decide ((α j).1.val % 2 = 0), fun j => (torusFirstStepModeQuotientEquiv T).symm (-x j))
  let G := ∏ j, finiteVolumeBBFLegGauge Λ τ (α j.succ).1 (x j)
  let gauge := ∏ j, torusFirstStepImageVertexPhase y
    (torusFirstStepImageLift Γ n q j, q.1 j)
  if jetWordOrder α = 0 ∧
      (Finset.univ.filter (fun j => q.1 j = true)).card =
        (Finset.univ.filter (fun j => q.1 j = false)).card then
    G⁻¹ * (∏ j, weight (q.1 j)) * gauge⁻¹ * torusFirstStepImagePhysicalBulkRow T y K n q
  else 0

set_option backward.isDefEq.respectTransparency false in
/-- Compare the full periodized planar image, expressed with the original
physical field normalization, to the regular projected bulk chart.
The image and the projection use the same quotient lifts, external
weights and leg gauges (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The constants are uniform for the recorded cutoff above the fixed positive
floor with shared row and exterior bounds. -/
theorem lastMode_movingUltraviolet_physicalPlanarChartError_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₀ : FirstStepFamilyConstants)
    (r : {x : ℝ // 0 < x}) :
    ∃ (aB cB B rate : ℝ), 0 < aB ∧ 0 < cB ∧ 0 < B ∧ 0 < rate ∧
    ∀ᶠ β : ℝ in atTop,
    ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C),
        pressure ≤ freeDimerPressure D.weights →
        C₀.scale ≤ C.scale →
        C.ordinaryMass = C₀.ordinaryMass → C.rowExponent = C₀.rowExponent →
        C.rowMass = C₀.rowMass → C.externalExponent = C₀.externalExponent →
        C.externalMass = C₀.externalMass →
        firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r.val) * Real.sqrt C.scale ≤ pressure / 32 →
    ∀ (member : ι) (sites : ℕ ≃ HexCoord)
      (T : RGTorusShape) (hT : T ∈ A.tori) (y : Fin 3 → ℂ),
    ∀ (p₀ : Fin 2 → ℝ × ℝ)
      (cut : TorusFirstStepCutoff) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let Γ := rgPeriodLattice T.basis
    let Λ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p₀ (torusFirstStepOrientationCharacter y)⁻¹
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      A.planarLift T hT (P.val j).val (P.val j).property
    let hi {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      torusFirstTrees_canonicalLift_injective A T hT (P.val j)
    let c U := ∑' m : ℕ, ∑' P : Regular m,
      lastMode_regularBulkFibreCoordinate Q L M (p P) (hi P) y D member r.val out sites U /
        ((m + 1).factorial : ℂ)
    let b j := (out j).2
    let pos j := -torusFirstStepModeQuotientEquiv T (out j).1
    let v : ℂ := Fintype.card (HexCoord ⧸ Λ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let fourier := lastModeFourierNormalization T
    let rB := r.val / Real.sqrt cut.cutoff.d.1
    let rW := r.val * Real.sqrt cut.cutoff.d.1
    let weight (b : Bool) := if b then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let coeff (U : Finset (Fin (2 * d))) :=
      (if (U.filter (fun j => b j = true)).card = (U.filter (fun j => b j = false)).card
        then c U else 0) * ∏ i, weight (b (U.orderEmbOfFin rfl i))
    let K := lastMode_ultravioletGroupedSiteRows b pos coeff
    (∀ n (q : TorusFirstStepImageRow Γ n),
      Summable (fun z => ‖lastMode_movingBulkRowTerm Q L M D member r.val sites T y n q z‖)) →
    ∀ (κ ρ s : ℝ), 0 < ρ → 0 < s → 2 * ρ * Real.sqrt s ≤ r.val → κ * Real.sqrt s ≤ aB →
    let planar := lastMode_ultravioletPhysicalPlanarRows T y cut r.val p₀
      (movingFirstStepSignedKernel Q D L M r.val sites member)
    finiteVolumeJetRowNorm Λ (fun n α x => planar n α x -
      finiteVolumeBBFAlternatingRow Λ τ
        (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ K) n) α x) κ ρ s ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5))))) := by
  let cutoff := min A.cstar (18 * A.shapeConstant)⁻¹
  have hcut : 0 < cutoff :=
    lt_min A.cstar_pos (inv_pos.mpr (mul_pos (by norm_num) A.shapeConstant_pos))
  obtain ⟨aB, cB, B, rate, haB, hcB, hB, hrate, hbulk⟩ :=
    lastMode_movingPhysicalBulkRow_regularInjectiveError_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C₀ r.val r.property.le cutoff hcut (min_le_right _ _)
  refine ⟨aB, cB, B, rate, haB, hcB, hB, hrate, ?_⟩
  filter_upwards [hbulk] with β hbulk
  intro L M hβ ξ hξ Q ι C D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y p₀ cut d out Γ Λ τ Regular p hi c b pos
    v nsite fourier rB rW weight coeff K hsum κ ρ s hρ hs hradius ha planar
  let bulk n := torusFirstStepImagePhysicalBulkRow T y
    (movingFirstStepSignedKernel Q D L M r.val sites member) n
  let regular n (q : TorusFirstStepImageRow Γ n) :=
    if Function.Injective (torusFirstStepImageRowGenerator T n q) then
      ∑' j : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))),
        if torusFirstStepImageTorusLarge T cutoff j then 0 else
          ∑' u : (Fin (n + 1) → Γ) × {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
            ∃ hi, torusFirstStepCanonicalTupleProject T i hi = j},
          lastMode_movingBulkRowTerm Q L M D member r.val sites T y n q (u.1, u.2.val)
    else 0
  let mass n q := ‖bulk n q - regular n q‖
  let row n α x := planar n α x - finiteVolumeBBFAlternatingRow Λ τ
    (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ K) n) α x
  have hτ (w : Fin 2) (z : HexCoord) : ‖τ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p₀ w) z *
      (torusFirstStepOrientationCharacter y)⁻¹ z‖ = 1
    rw [norm_mul, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one,
      mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hzero (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → HexCoord ⧸ Λ)
      (hn : jetWordOrder α ≠ 0) : row n α x = 0 := by
    have hz := ultravioletGroupedAlternatingRow_eq_zero_of_order_ne_zero Λ τ b pos coeff n α x hn
    change planar n α x - _ = 0
    rw [hz]
    simp [planar, lastMode_ultravioletPhysicalPlanarRows, hn]
  have hrow (n : ℕ) (q : TorusFirstStepImageRow Γ n) (w : Fin (n + 2) → Fin 2) :
      ‖row n (ultravioletWordLabels id q.1 w) (fun j => -torusFirstStepModeQuotientEquiv T (q.2 j))‖ ≤
        r.val⁻¹ ^ (n + 2) * mass n q := by
    let α := ultravioletWordLabels id q.1 w
    let x j := -torusFirstStepModeQuotientEquiv T (q.2 j)
    let G := ∏ j, finiteVolumeBBFLegGauge Λ τ (α j.succ).1 (x j)
    let gauge := ∏ j, torusFirstStepImageVertexPhase y (torusFirstStepImageLift Γ n q j, q.1 j)
    let bal := (Finset.univ.filter (fun j => q.1 j = true)).card =
      (Finset.univ.filter (fun j => q.1 j = false)).card
    have hα : jetWordOrder α = 0 := by
      simp [α, jetWordOrder, ultravioletWordLabels, JetMultiIndex.order, JetMultiIndex.zero]
    have hq : ((fun j => decide ((α j).1.val % 2 = 0)),
        fun j => (torusFirstStepModeQuotientEquiv T).symm (-x j)) = q := by
      apply Prod.ext
      · funext j
        have hblack (u : Fin 2) : (jetBlackLabel u).val % 2 = 0 := by simp [jetBlackLabel]
        have hwhite (u : Fin 2) : (jetWhiteLabel u).val % 2 ≠ 0 := by simp [jetWhiteLabel]
        cases h : q.1 j <;> simp [α, h, ultravioletWordLabels, hblack, hwhite]
      · funext j
        simp [x]
    have hf := lastMode_movingRegularBulk_physicalChart_eq_projectedFibre_of_summable
      Q hT L M y D member r.val sites out cut τ n q w (hsum n)
    change finiteVolumeBBFAlternatingRow Λ τ
      (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ K) n) α x =
        G⁻¹ * (∏ j, weight (q.1 j)) * gauge⁻¹ * regular n q at hf
    have hplanar : planar n α x =
        if bal then G⁻¹ * (∏ j, weight (q.1 j)) * gauge⁻¹ * bulk n q else 0 := by
      let normalize (q₀ : TorusFirstStepImageRow Γ n) :=
        if jetWordOrder α = 0 ∧
            (Finset.univ.filter (fun j => q₀.1 j = true)).card =
              (Finset.univ.filter (fun j => q₀.1 j = false)).card then
          G⁻¹ * (∏ j, weight (q₀.1 j)) *
            (∏ j, torusFirstStepImageVertexPhase y (torusFirstStepImageLift Γ n q₀ j, q₀.1 j))⁻¹ *
            bulk n q₀
        else 0
      change normalize ((fun j => decide ((α j).1.val % 2 = 0)),
        fun j => (torusFirstStepModeQuotientEquiv T).symm (-x j)) = _
      rw [hq]
      simp only [normalize, hα, true_and, bal, gauge]
    change ‖row n α x‖ ≤ _
    by_cases hb : bal
    · unfold row
      rw [hplanar, ite_eq_left hb, hf, ← mul_sub, norm_mul]
      have hG : ‖G‖ = 1 := by simp [G, norm_prod, finiteVolumeBBFLegGauge_norm Λ τ hτ]
      have hg : ‖gauge‖ = 1 := by
        simp only [gauge, norm_prod, torusFirstStepImageVertexPhase, norm_mul,
          torusFirstStepLocalGauge_norm, mul_one]
        apply Finset.prod_eq_one
        intro j _
        unfold torusFirstStepImageColourSign
        split <;> norm_num
      rw [norm_mul, norm_mul, norm_inv, norm_inv, hG, hg, inv_one, one_mul, mul_one, norm_prod]
      have hw := physicalPlanar_weight_norm (T := T) y cut r.val q.1 hb
      change (∏ j, ‖weight (q.1 j)‖) = |r.val|⁻¹ ^ (n + 2) at hw
      rw [hw, abs_of_pos r.property]
    · have hz : regular n q = 0 := by
        have hf (u) := lastMode_movingBulkRowTerm_unbalanced Q L M D member r.val sites T y n q u hb
        unfold regular
        split_ifs
        · simp only [hf, tsum_zero, ite_self]
        · rfl
      change ‖planar n α x - _‖ ≤ _
      rw [hplanar, ite_eq_right hb, hf, hz, mul_zero, sub_zero, norm_zero]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr r.property.le) _) (norm_nonneg _)
  refine (lastMode_ultravioletReflectedRowNorm_le_physicalMass T row mass r.val κ ρ s aB
    r.property hρ hs hradius ha hzero hrow).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (hbulk L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hsmall member sites T hT y) bot_le

set_option backward.isDefEq.respectTransparency false in
/-- Compare the full periodized planar image, expressed with the original
physical field normalization, to the regular projected bulk chart.
The image and the projection use the same quotient lifts, external
weights and leg gauges (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_physicalPlanarChartError_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C : FirstStepFamilyConstants)
    (r : {x : ℝ // 0 < x})
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r.val) * Real.sqrt C.scale ≤
      pressure / 32) :
    ∃ (aB cB B rate : ℝ), 0 < aB ∧ 0 < cB ∧ 0 < B ∧ 0 < rate ∧
    ∀ᶠ β : ℝ in atTop,
    ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} (D : FirstStepFamilyData ι C), pressure ≤ freeDimerPressure D.weights →
    ∀ (member : ι) (sites : ℕ ≃ HexCoord)
      (T : RGTorusShape) (hT : T ∈ A.tori) (y : Fin 3 → ℂ),
    ∀ (p₀ : Fin 2 → ℝ × ℝ)
      (cut : TorusFirstStepCutoff) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let Γ := rgPeriodLattice T.basis
    let Λ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p₀ (torusFirstStepOrientationCharacter y)⁻¹
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      A.planarLift T hT (P.val j).val (P.val j).property
    let hi {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      torusFirstTrees_canonicalLift_injective A T hT (P.val j)
    let c U := ∑' m : ℕ, ∑' P : Regular m,
      lastMode_regularBulkFibreCoordinate Q L M (p P) (hi P) y D member r.val out sites U /
        ((m + 1).factorial : ℂ)
    let b j := (out j).2
    let pos j := -torusFirstStepModeQuotientEquiv T (out j).1
    let v : ℂ := Fintype.card (HexCoord ⧸ Λ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let fourier := lastModeFourierNormalization T
    let rB := r.val / Real.sqrt cut.cutoff.d.1
    let rW := r.val * Real.sqrt cut.cutoff.d.1
    let weight (b : Bool) := if b then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let coeff (U : Finset (Fin (2 * d))) :=
      (if (U.filter (fun j => b j = true)).card = (U.filter (fun j => b j = false)).card
        then c U else 0) * ∏ i, weight (b (U.orderEmbOfFin rfl i))
    let K := lastMode_ultravioletGroupedSiteRows b pos coeff
    (∀ n (q : TorusFirstStepImageRow Γ n),
      Summable (fun z => ‖lastMode_movingBulkRowTerm Q L M D member r.val sites T y n q z‖)) →
    ∀ (κ ρ s : ℝ), 0 < ρ → 0 < s → 2 * ρ * Real.sqrt s ≤ r.val → κ * Real.sqrt s ≤ aB →
    let planar := lastMode_ultravioletPhysicalPlanarRows T y cut r.val p₀
      (movingFirstStepSignedKernel Q D L M r.val sites member)
    finiteVolumeJetRowNorm Λ (fun n α x => planar n α x -
      finiteVolumeBBFAlternatingRow Λ τ
        (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ K) n) α x) κ ρ s ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5))))) := by
  obtain ⟨aB, cB, B, rate, haB, hcB, hB, hrate, H⟩ :=
    lastMode_movingUltraviolet_physicalPlanarChartError_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C r
  refine ⟨aB, cB, B, rate, haB, hcB, hB, hrate, ?_⟩
  filter_upwards [H] with β H
  intro L M hβ ξ hξ Q ι D hpressure
  exact H L M hβ ξ hξ Q D hpressure le_rfl rfl rfl rfl rfl rfl hsmall

/-- Compare the full periodized planar image, expressed with the original
physical field normalization, to the regular projected bulk chart.
The image and the projection use the same quotient lifts, external
weights and leg gauges (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_physicalPlanarChartError_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (r : {x : ℝ // 0 < x})
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r.val) * Real.sqrt C.scale ≤
      freeDimerPressure D.weights / 32) :
    ∃ (aB cB B rate : ℝ), 0 < aB ∧ 0 < cB ∧ 0 < B ∧ 0 < rate ∧
    ∀ᶠ β : ℝ in atTop,
    ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (member : ι) (sites : ℕ ≃ HexCoord)
      (T : RGTorusShape) (hT : T ∈ A.tori) (y : Fin 3 → ℂ),
    ∀ (p₀ : Fin 2 → ℝ × ℝ)
      (cut : TorusFirstStepCutoff) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let Γ := rgPeriodLattice T.basis
    let Λ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p₀ (torusFirstStepOrientationCharacter y)⁻¹
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      A.planarLift T hT (P.val j).val (P.val j).property
    let hi {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      torusFirstTrees_canonicalLift_injective A T hT (P.val j)
    let c U := ∑' m : ℕ, ∑' P : Regular m,
      lastMode_regularBulkFibreCoordinate Q L M (p P) (hi P) y D member r.val out sites U /
        ((m + 1).factorial : ℂ)
    let b j := (out j).2
    let pos j := -torusFirstStepModeQuotientEquiv T (out j).1
    let v : ℂ := Fintype.card (HexCoord ⧸ Λ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let fourier := lastModeFourierNormalization T
    let rB := r.val / Real.sqrt cut.cutoff.d.1
    let rW := r.val * Real.sqrt cut.cutoff.d.1
    let weight (b : Bool) := if b then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let coeff (U : Finset (Fin (2 * d))) :=
      (if (U.filter (fun j => b j = true)).card = (U.filter (fun j => b j = false)).card
        then c U else 0) * ∏ i, weight (b (U.orderEmbOfFin rfl i))
    let K := lastMode_ultravioletGroupedSiteRows b pos coeff
    (∀ n (q : TorusFirstStepImageRow Γ n),
      Summable (fun z => ‖lastMode_movingBulkRowTerm Q L M D member r.val sites T y n q z‖)) →
    ∀ (κ ρ s : ℝ), 0 < ρ → 0 < s → 2 * ρ * Real.sqrt s ≤ r.val → κ * Real.sqrt s ≤ aB →
    let planar := lastMode_ultravioletPhysicalPlanarRows T y cut r.val p₀
      (movingFirstStepSignedKernel Q D L M r.val sites member)
    finiteVolumeJetRowNorm Λ (fun n α x => planar n α x -
      finiteVolumeBBFAlternatingRow Λ τ
        (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ K) n) α x) κ ρ s ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (B * Real.exp (-rate * Real.rpow β (2 / 5))))) := by
  obtain ⟨aB, cB, B, rate, haB, hcB, hB, hrate, hbound⟩ :=
    lastMode_movingUltraviolet_physicalPlanarChartError_uniform_of_pressureFloor A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C r hsmall
  exact ⟨aB, cB, B, rate, haB, hcB, hB, hrate,
    hbound.mono fun _ h L M hβ ξ hξ Q => h L M hβ ξ hξ Q D le_rfl⟩

end TiltedIsing.Impl.Transfer
