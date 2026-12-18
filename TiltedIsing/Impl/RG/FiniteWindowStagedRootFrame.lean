-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMovingRatioSection
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.Reference.LatticeMixedPlacement
import all TiltedIsing.Impl.RG.SelectedMovingRatioOccurrenceMass
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSubsetEngineering
import all TiltedIsing.Impl.Reference.PositionTorusTupleMass
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv

/-! # The root-frame retained-subset coefficient and its total variation 

FINDING. The retained-subset coefficient `K.coefficient` of the torus geometry re-pins
the retained legs at the first retained leg (`reanchor`, with the image phase), so its plain word is
the word of the *anchored* kernel. The mixed connected tuple with a plain root (kernel in absolute
positions) and restored base vertices is, on a coordinate `S` of nonzero total momentum, NOT the word
of an anchored kernel: the first retained leg may carry the absolute position of the root kernel. The
correct presenting kernel is the *root-frame* coefficient: the same sum of placed histories, with the
root at translation `0`, the output positions left as they are placed, and no phase
(`stagedRootFrameGeometry`). This file proves that the total variation bounds of
`Packet9FiniteWindowStagedRootedPlaced` / `Packet9FiniteWindowStagedRootedTuple` hold verbatim for it
(the section estimate there is independent of the output map; the test is the constant `1`). -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Grassmann TwoBlock

/-- The root-frame form of a position-shell geometry: the output pin is removed (the retained
positions are kept as placed, the root vertex sitting at its own kernel positions) and the image
phase is `1`. -/
def stagedRootFrameGeometry (G : NativePositionShellGeometry) : NativePositionShellGeometry :=
  { G with reanchor := fun _ x => x, phase := fun _ _ => 1 }

/-- **The root-frame placed history in total variation** (PROVEN: the proof of `stagedRootedPlacedHistory_variation_le_atRatio` with the output pin and the image phase removed).  Quantifier order: the selected
member `P`; absolute constant `B > 0` (the line constant of the central section); then the chart
`i`, the ratio `z` with `‖z‖ ≤ 1/2`, the stage `j`, the torus size `L` with `1 ≤ 2^{-j} L`, the
placement data, finite-variation kernels `U k`: the total variation of the placed history row is at
most `∏_k ‖U_k‖_TV` times `‖factor‖ (B/s)^r (384 s/π²)^{q-r} (2 s)^K`, `s = 2^{-j}`,
`r + 1` the number of vertices, `q` the number of Wick pairs, `K` the number of contracted
derivatives. -/
theorem stagedRootFramePlacedHistory_variation_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖z‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L → 1 ≤ R * L →
      ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
        [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
      {r q n m : ℕ} {f src : Fin (r+1) → ℕ}
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
        (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ k, Fin (f k))
        (hb : A.blackVertex = fun k => (pick (.inl k)).1)
        (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
        (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
        (root : Fin (r+1)) (χ ψ : Fin q → Bool)
        (dirs : ∀ k, Fin (f k) → List (Fin 2)),
        (∀ k l, (dirs k l).length ≤ 2) →
        ∀ (keepSource : Fin m → Σ k, Fin (src k)) (anchor : Fin n ⊕ Fin m)
          (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
          [∀ k, IsFiniteMeasure (U k).variation] (factor : ℂ),
          let K := (∑ h : Fin q, (dirs (pick (.inl h)).1 (pick (.inl h)).2).length) +
            ∑ h : Fin q, (dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2).length
          let row := nativePositionPlacedHistoryRow (stagedRootFrameGeometry (selectedTorusGeometryAtRatio D z j L))
            A pick H root χ ψ dirs keepSource anchor U factor
          row.variation univ ≤
              (∏ k, (U k).variation univ) * (‖factor‖ₑ * (ENNReal.ofReal (B/R)^r *
                ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) * ENNReal.ofReal ((2*R)^K))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hSec⟩ := selectedTorusPlacement_weightedSection_le_atRatio P
  refine ⟨B, hB, ?_⟩
  intro i z j D R hz L hL hside _ _ r q n m f src A pick hb hw H root χ ψ dirs
    hDirs keepSource anchor U hUfin factor K row
  let T := (packet7InitialRadius D / 2) * L
  let u : Finset (Fin (2*n)) :=
    Finset.univ.map ⟨Fin.castLE (by omega : n ≤ 2*n), Fin.castLE_injective _⟩
  have hu : u.card = n := by simp [u]
  let Ebas := fun k : Fin n => Pi.basisFun ℂ (Fin (2*n)) (u.orderEmbOfFin hu k)
  have hUnit : (monomialBasis n).coord u (ExteriorAlgebra.ιMulti ℂ n Ebas) = 1 := by
    have heq : monomialBasis n u = ExteriorAlgebra.ιMulti ℂ n Ebas := by
      change (Pi.basisFun ℂ (Fin (2*n))).ExteriorAlgebra u = _
      rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2*n))) hu,
        ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
      rfl
    rw [← heq, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  let S := H.1.val
  let Y := ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ
  let X := Fin S.toList.length → ℝ × ℝ
  let μ := referenceUV_coefficientProduct U
  let mC := Measure.pi (fun _ : Fin S.toList.length =>
    (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2)))
  let shift (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let retained (p : Y × X) : (Fin n ⊕ Fin m) → ℝ × ℝ :=
    Sum.elim
      (fun l => shift p (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
      (fun l => shift p (keepSource l).1 (.inr (keepSource l).2))
  let keep (p : Y × X) := retained p
  let da (k : Fin q) := dirs (pick (.inl k)).1 (pick (.inl k)).2
  let ea (k : Fin q) := dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2
  let bl (p : Y × X) (k : Fin q) := shift p (pick (.inl k)).1 (.inl (pick (.inl k)).2)
  let wh (p : Y × X) (k : Fin q) := shift p (pick (.inr (.inl k))).1 (.inl (pick (.inr (.inl k))).2)
  let mat (p : Y × X) := torusCovarianceAtRatio D z j L χ ψ (bl p) (wh p) da ea
  let G (p : Y × X) := (1 : ℂ) * (1 * nativePositionHistoryDensity A (mat p) S H.2.val)
  let C := ENNReal.ofReal (B/R)^r * ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) *
    ENNReal.ofReal ((2*R)^K)
  have hRow : nativePositionPlacedHistoryRow (stagedRootFrameGeometry (selectedTorusGeometryAtRatio D z j L))
      A pick H root χ ψ dirs keepSource anchor U 1 =
        pinnedHistoryPushforward μ mC G keep := rfl
  have hLen : S.toList.length = r := wickSpanningTrees_toList_length S H.1.property
  let : Nonempty (Fin n ⊕ Fin m) := ⟨anchor⟩
  have hW1 (v : ℝ × ℝ) :
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (referenceUV_steinerEdgeWeight 0 (R • v) 0) := by
    rw [ENNReal.one_le_ofReal]
    unfold referenceUV_steinerEdgeWeight
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
    exact one_le_pow₀ (by linarith [dist_nonneg (x := R • v) (y := (0 : ℝ × ℝ))])
  have hSection (y : Y) : (∫⁻ x, ‖G (y,x)‖ₑ *
      (fun _ : (Fin n ⊕ Fin m) → ℝ × ℝ => (1 : ℝ≥0∞)) (keep (y,x)) ∂mC) ≤
      (∏ k, (fun (k : Fin (r+1)) (_ : (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) => (1 : ℝ≥0∞)) k (y k)) *
        C := by
    as_aux_lemma =>
      have hchart := nativeLabelledPlacementChart_retainedSources T R 0 le_rfl A pick hb hw H root
        y keepSource anchor
      have hd (x : X) : ‖G (y,x)‖ₑ *
          (fun _ : (Fin n ⊕ Fin m) → ℝ × ℝ => (1 : ℝ≥0∞)) (keep (y,x)) =
          ‖(fun _ : X => (1 : ℂ)) x *
            referenceUV_markedDensity A id id Ebas (mat (y,x)) u S H.2.val‖ₑ := by
        dsimp only [G]
        rw [mul_one, one_mul, one_mul, one_mul,
          referenceUV_markedDensity_eq_nativePositionHistoryDensity, hUnit, mul_one]
      have h := hSec i z j hz hL hside 0 le_rfl hκ₀.le A Ebas u S H.2.val χ ψ da ea
        (fun h => by
          have h₁ := hDirs (pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val h))).1
            (pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val h))).2
          have h₂ := hDirs (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)))).1
            (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)))).2
          exact Nat.add_le_add h₁ h₂)
        (fun x => bl (y,x)) (fun x => wh (y,x)) hchart.1 (fun _ => 1) 1
        (fun x => by
          rw [enorm_one, one_mul]
          exact Finset.one_le_prod fun h _ => hW1 (x h))
      have h' : (∫⁻ x, ‖(1:ℂ) *
            referenceUV_markedDensity A id id Ebas (mat (y,x)) u S H.2.val‖ₑ ∂mC) ≤
          (1 * ‖(monomialBasis n).coord u (ExteriorAlgebra.ιMulti ℂ n Ebas)‖ₑ) *
            (ENNReal.ofReal (B/R)^S.toList.length *
              ENNReal.ofReal (((384/Real.pi^2)*R)^(q-S.toList.length)) *
              ENNReal.ofReal ((2*R)^K)) := h
      calc (∫⁻ x, ‖G (y,x)‖ₑ *
            (fun _ : (Fin n ⊕ Fin m) → ℝ × ℝ => (1 : ℝ≥0∞)) (keep (y,x)) ∂mC)
          = ∫⁻ x, ‖(1:ℂ) *
            referenceUV_markedDensity A id id Ebas (mat (y,x)) u S H.2.val‖ₑ ∂mC :=
            lintegral_congr fun x => by simpa using hd x
        _ ≤ _ := h'
        _ = _ := by
          rw [hUnit, enorm_one, mul_one, one_mul, Finset.prod_const_one, one_mul, hLen]
  have hShift : Measurable shift := nativePositionHistoryPlacement_measurable A pick H root
  have hRetained : Measurable retained := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hShift)
    | inr l => exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hShift)
  have hkeep : Measurable keep := hRetained
  have hPos (v : Σ k, Fin (f k)) : Measurable (fun p : Y × X => shift p v.1 (.inl v.2)) :=
    (measurable_pi_apply (.inl v.2 : Fin (f v.1) ⊕ Fin (src v.1))).comp
      ((measurable_pi_apply v.1).comp hShift)
  have hBlack : Measurable bl := Measurable.of_eval fun k => hPos (pick (.inl k))
  have hWhite : Measurable wh := Measurable.of_eval fun k => hPos (pick (.inr (.inl k)))
  have hG : Measurable G := by
    have hMat := (measurable_torusCovarianceAtRatio D z j hL χ ψ da ea).comp
      (hBlack.prodMk hWhite)
    have hDensity := (continuous_nativePositionHistoryDensity A S H.1.property
      H.2.val).measurable.comp hMat
    exact measurable_const.mul (measurable_const.mul hDensity)
  have hC : C < ⊤ := by dsimp only [C]; finiteness
  have hVariation := (pinnedHistoryPushforward_finiteMass_of_section U mC G hG keep hkeep
    (fun _ => 1) measurable_const (fun _ => le_rfl)
    (fun (_ : Fin (r+1)) (_ : (Fin (f _) ⊕ Fin (src _)) → ℝ × ℝ) => (1 : ℝ≥0∞))
    (fun _ => measurable_const) (fun k => by simp)
    C hC hSection).2
  simp only [lintegral_one] at hVariation
  have hFactor := nativePositionPlacedHistoryRow_factor (stagedRootFrameGeometry (selectedTorusGeometryAtRatio D z j L))
    A pick H root χ ψ dirs keepSource anchor U factor
  have e1 : row.variation univ = ∫⁻ _, (1 : ℝ≥0∞) ∂(nativePositionPlacedHistoryRow
      (stagedRootFrameGeometry (selectedTorusGeometryAtRatio D z j L)) A pick H root χ ψ dirs keepSource anchor U
      factor).variation := by
    rw [lintegral_one]
  rw [e1, hFactor, hRow, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
    lintegral_one]
  refine (mul_le_mul' le_rfl hVariation).trans_eq ?_
  dsimp only [C]
  have hn : ((‖factor‖₊ : NNReal) : ℝ≥0∞) = ‖factor‖ₑ := rfl
  rw [hn]
  ac_rfl


end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann TwoBlock

/-- **The rooted retained-subset coefficient in total variation** (PROVEN). -/
theorem stagedRootFrameSubset_mass_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ Γ ≤ 16 * (768 / Real.pi^2) ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T := (packet7InitialRadius D / 2) * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      ‖z‖ ≤ 1/2 → 1 ≤ R*L →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ k, Fin (f k) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
        (∀ k l, (dirs k l).length ≤ 2) →
        ∀ (keep : Fin m → Σ k, Fin (src k))
          (U : ∀ k, VM (f k) (src k)) (factor : ℂ) (a : ℝ), 0 ≤ a →
        let ν := K.coefficient (stagedRootFrameGeometry (selectedTorusGeometryAtRatio D z j L))
          root dirs keep U (fun _ => 1) factor
        let C := ‖factor * (r.factorial : ℂ)⁻¹‖ₑ *
          ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
            R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees
            (fun k => f k - (K.slots k).card)) : ℝ≥0∞) *
            ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r)))
        (∀ k, 0 < f k) → (∀ k, IsFiniteMeasure (U k).variation) →
        IsFiniteMeasure ν.variation ∧
        ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
          ν.variation Set.univ ≤ (∏ k, (U k).variation Set.univ) * C := by
  classical
  obtain ⟨B, hB, hPlaced⟩ := stagedRootFramePlacedHistory_variation_le_atRatio P
  let G : ℝ := 384 / Real.pi^2
  let Γ := max 1 (16*G)
  have hπ : Real.pi ^ 2 ≤ 10 := by
    have := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hπ0 : 0 < Real.pi ^ 2 := by positivity
  refine ⟨16*B, Γ, by positivity, le_max_left _ _, ?_, ?_⟩
  · refine max_le ?_ ?_
    · rw [show (16 : ℝ) * (768 / Real.pi ^ 2) = 12288 / Real.pi ^ 2 by ring,
        le_div_iff₀ hπ0]
      linarith
    · have : 384 / Real.pi ^ 2 ≤ 768 / Real.pi ^ 2 := by gcongr; norm_num
      dsimp only [G]
      linarith
  intro i z j L hL D R T hz hside r m f src β K root dirs hDirs keep U factor a ha
    ν C hf hFin
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  haveI hUfin (k : Fin (r+1)) : IsFiniteMeasure (U k).variation := hFin k
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
  let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
  let d (l : Fin K.pairs) := dirs (K.pick (.inl l)).1 (K.pick (.inl l)).2
  let e (l : Fin K.pairs) := dirs (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2
  let F := factor * (r.factorial : ℂ)⁻¹
  let row (H : Hist) := nativePositionPlacedHistoryRow
    (stagedRootFrameGeometry (selectedTorusGeometryAtRatio D z j L)) A K.pick H root χ ψ dirs keep
    (.inl ⟨0,K.degree_pos⟩) U F
  let cost := ‖F‖ₑ * (ENNReal.ofReal (B/R)^r *
    ENNReal.ofReal ((G*R)^(K.pairs-r)) *
    ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e)))
  have hν : ν = ∑ H : Hist, row H := by
    unfold ν NativePositionRetainedSubset.coefficient
    simp only [one_pow, Finset.prod_const_one, mul_one, row, A, χ, ψ, F]
    rfl
  have hRow (H : Hist) : (row H).variation Set.univ ≤ (∏ k, (U k).variation Set.univ) * cost := by
    simpa only [row, d, e, ordinaryJetOrder, G, F, cost, R, T, D] using
      hPlaced i z j hz hL hside A K.pick rfl rfl H root χ ψ dirs
        hDirs keep (.inl ⟨0,K.degree_pos⟩) U F
  have hn (k : Fin (r+1)) : (U k).variation Set.univ ≠ ⊤ := (hFin k).measure_univ_lt_top.ne
  have hCost : cost ≠ ⊤ := by unfold cost; finiteness
  have hRowFinite (H : Hist) : IsFiniteMeasure (row H).variation :=
    ⟨(hRow H).trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun k _ => hn k) hCost))⟩
  refine ⟨?_, ?_⟩
  · rw [hν]
    letI (H : Hist) := hRowFinite H
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _)
  by_cases hq : r ≤ K.pairs
  · have hCapacity (k : Fin (r+1)) :
        Nat.card {v : Fin K.pairs ⊕ Fin K.pairs //
          Sum.elim A.blackVertex A.whiteVertex v = k} = f k - (K.slots k).card := by
      let p := Classical.choice (centeredProjected_placement_exists K.slots)
      rw [← p.property.2]
      exact referenceUV_torusPlaced_capacity β p.val K.balanced k
    have hCard := jetKernelOneStep_wick_histories_card_le A.blackVertex A.whiteVertex
    rw [funext hCapacity] at hCard
    have hMass :
        ν.variation Set.univ ≤ (∏ k, (U k).variation Set.univ) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees
            (fun k => f k - (K.slots k).card)) : ℝ≥0∞) *
            (‖F‖ₑ * ENNReal.ofReal (B/R)^r *
              ENNReal.ofReal ((G*R)^(K.pairs-r)) *
              ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e)))) := by
      rw [hν]
      have h1 := referenceUV_weightedVariation_finsetSum_le Finset.univ row (fun _ => (1 : ℝ≥0∞))
      simp only [lintegral_one] at h1
      refine h1.trans ?_
      calc
        _ ≤ ∑ H : Hist, (∏ k, (U k).variation Set.univ) * cost := Finset.sum_le_sum fun H _ => hRow H
        _ = (∏ k, (U k).variation Set.univ) * ((Fintype.card Hist : ℝ≥0∞) * cost) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          ac_rfl
        _ ≤ _ := by
          rw [← Nat.card_eq_fintype_card]
          unfold cost
          rw [show ‖F‖ₑ * (ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((G*R)^(K.pairs-r)) *
              ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e))) =
            ‖F‖ₑ * ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((G*R)^(K.pairs-r)) *
              ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e)) by ac_rfl]
          exact mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast hCard) le_rfl)
    simpa only [C, F, mul_assoc] using K.engineeringMass_le_of_historyMass hq dirs hDirs a B G R Γ ha
      hB.le (by dsimp [G]; positivity) hR (le_max_right _ _) (∏ k, (U k).variation Set.univ) _ F hMass
  · let : IsEmpty Hist := ⟨fun H => by
      have hLength : H.1.val.toList.length = r :=
        wickSpanningTrees_toList_length H.1.val H.1.property
      have hPairs : H.1.val.toList.length ≤ K.pairs := contractionHistory_le H.2.val
      omega⟩
    rw [hν]
    simp

/-- **The rooted connected tuple sum in total variation** (PROVEN).  Quantifier order: the selected
member `P`; absolute constants `B > 0`, `1 ≤ Γ ≤ 16 · 768/π²` (depending on `P` only; the upper bound is the
explicit value `Γ = max 1 (16 · 384/π²)` and gives `4 √Γ ≤ H/5` for `H ≥ 20 √(16 · 768/π²)`); then the chart `i`, the
ratio `z` with `‖z‖ ≤ 1/2`, the stage `j` (`s = 2^{-j}`), the torus size `L` with `1 ≤ s L`, the
field weights `a ≥ 0`, `A ≥ a + 4√Γ`; then `r ≥ 1` (so `r + 1` vertices), the leg counts `f k > 0`,
a root vertex, finite-variation kernels `U k` and the derivative lists (at most two per leg):
the weighted sum over all retained-leg subsets `K` of the total variation of the coefficient measure
`ν K` is at most `∏_k ‖U_k‖_TV` times
`‖factor / r!‖ s^{∑ f/2 + ∑ |α_k| - 2r} (r-1)!/4^{r+1} (B/Γ)^r A^{∑ f}`.
The root `U_root` enters through its total variation only: the `r` translations of the non-root
vertices are integrated against their parent lines (`B/s` each, giving the `s^{-2r}` after the
weights), the remaining lines and Gram pairs sit at `Γ s`. -/
theorem stagedRootFrameTuple_mass_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ Γ ≤ 16 * (768 / Real.pi^2) ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T := (packet7InitialRadius D / 2) * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      ‖z‖ ≤ 1/2 → 1 ≤ R*L →
      ∀ (a A : ℝ), 0 ≤ a →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ} (β : ∀ k, Fin (f k) → Bool × Bool),
        0 < r → a + 4*Real.sqrt Γ ≤ A →
        ∀ (root : Fin (r+1)) (dirs : ∀ k, Fin (f k) → List (Fin 2))
          (keep : Fin m → Σ k, Fin (src k)) (U : ∀ k, VM (f k) (src k)) (factor : ℂ),
          (∀ k l, (dirs k l).length ≤ 2) → (∀ k, 0 < f k) →
          (∀ k, IsFiniteMeasure (U k).variation) →
          let ν (K : NativePositionRetainedSubset f β) :=
            K.coefficient (stagedRootFrameGeometry (selectedTorusGeometryAtRatio D z j L))
              root dirs keep U (fun _ => 1) factor
          (∀ K, IsFiniteMeasure (ν K).variation) ∧
          (∑' K, ENNReal.ofReal ((a * Real.sqrt R)^K.degree *
              R^(ordinaryJetOrder (K.directions dirs))) * (ν K).variation Set.univ) ≤
            (∏ k, (U k).variation Set.univ) * (‖factor * (r.factorial : ℂ)⁻¹‖ₑ *
              ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
                R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)) *
              ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k))) := by
  obtain ⟨B, Γ, hB, hΓ, hΓ', hSubset⟩ := stagedRootFrameSubset_mass_atRatio P
  refine ⟨B, Γ, hB, hΓ, hΓ', ?_⟩
  intro i z j L hL D R T hz hside a A ha r m f src β hr hReserve root dirs keep U factor hDirs hf
    hFin ν
  let E := ‖factor * (r.factorial : ℂ)⁻¹‖ₑ *
    ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))
  have hEach (K : NativePositionRetainedSubset f β) :=
    hSubset i z j L hL hz hside K root dirs hDirs keep U factor a ha hf hFin
  refine ⟨fun K => (hEach K).1, ?_⟩
  have h := positionSubsetSum_le_of_treeBound (β := β) hr B Γ a A hB.le hΓ ha hReserve
    (fun K => ENNReal.ofReal ((a * Real.sqrt R)^K.degree *
      R^(ordinaryJetOrder (K.directions dirs))) * (ν K).variation Set.univ)
    ((∏ k, (U k).variation Set.univ) * E)
    (fun K => (hEach K).2.trans_eq (mul_assoc (∏ k, (U k).variation Set.univ) E _).symm)
  exact h.trans_eq (mul_assoc _ _ _)


end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
