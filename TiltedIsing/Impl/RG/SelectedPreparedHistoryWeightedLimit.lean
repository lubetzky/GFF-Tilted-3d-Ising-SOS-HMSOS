-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlacedHistoryVariation
import TiltedIsing.Impl.Reference.LatticeMixedCoefficients

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators
open TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- A signed placed history with moving incoming words converges in the
receiving spatial weight. The same bound applies to rows with external
fermions, so it can be used in the fixed-depth recursion. -/
theorem packet8_selectedPlacedHistory_weightedVariation_of_movingInputs
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {r q t m d : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : A.blackVertex = fun i => (pick (.inl i)).1)
    (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (hDirs : ∀ i a, (dirs i a).length ≤ 2)
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (hUnit : (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t e) = 1)
    (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (hEven : ∀ i, Even (f i)) (ht : Even t)
    (V : {L : ℝ // 0 < L} → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (V L i).variation]
    (M : ℝ≥0∞) (hM : M ≠ ⊤) (ε : {L : ℝ // 0 < L} → ℝ≥0∞)
    (hε : Tendsto ε (Filter.comap Subtype.val atTop) (𝓝 0)),
    let D := packet7C3SelectedChart P i
    let R : ℝ := ((2 : ℝ)^j)⁻¹
    let Side := {L : ℝ // 0 < L}
    let l : Filter Side := Filter.comap Subtype.val atTop
    let T (L : Side) := packet7InitialRadius D / 2 * L.val
    ∀ κ, 0 ≤ κ → κ ≤ cap →
    (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
    (∀ᶠ L in l,
      letI : Fact (0 < R * T L) := ⟨mul_pos (by positivity)
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      ∀ i, let w y := referenceUV_torusSteinerWeight (R * T L) κ (R • y)
      (∫⁻ y, w y ∂(U i).variation) ≤ M ∧
      (∫⁻ y, w y ∂(V L i).variation) ≤ M ∧
      (∫⁻ y, w y ∂(V L i - U i).variation) ≤ ε L) →
    Tendsto (fun L : Side =>
      letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      letI : Fact (0 < R * T L) := ⟨mul_pos (by positivity) Fact.out⟩
      ∫⁻ z, referenceUV_torusSteinerWeight (R * T L) κ (R • z)
        ∂(nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L.val)
          A pick H root χ ψ dirs keepSource anchor (V L) factor -
        nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
          A pick H root χ ψ dirs keepSource anchor U factor).variation) l (𝓝 0) := by
  classical
  obtain ⟨κ₁, hκ₁, hPlane⟩ := selectedPositionPlacedHistory_weightedVariation_tendsto P
  obtain ⟨B, κ₂, _, hκ₂, hTorus⟩ := selectedPositionTorusHistory_weightedCoefficient P
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j hz r q t m d f src A pick hb hw H root χ ψ dirs hDirs keepSource anchor
    e u hUnit hSlots U _ factor hEven ht V _ M hM ε hε D R Side l T κ hκ hcap hWin hIncoming
  have hFixed := hPlane i g j hz A pick hb hw H root χ ψ dirs hDirs keepSource anchor
    hSlots U factor κ hκ (hcap.trans (min_le_left _ _)) hWin
  let ν := nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
    A pick H root χ ψ dirs keepSource anchor U factor
  let hT (L : Side) : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) L.property
  let row (L : Side) (Y : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :=
    letI : Fact (0 < T L) := ⟨hT L⟩
    nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L.val)
      A pick H root χ ψ dirs keepSource anchor Y factor
  let w (L : Side) (z : (Fin t ⊕ Fin m) → ℝ × ℝ) :=
    letI : Fact (0 < R*T L) := ⟨mul_pos (by positivity) (hT L)⟩
    referenceUV_torusSteinerWeight (R*T L) κ (R • z)
  let kCon := (∑ h : Fin q, (dirs (pick (.inl h)).1 (pick (.inl h)).2).length) +
    ∑ h : Fin q, (dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2).length
  let K := ENNReal.ofReal (B/R)^r * ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) *
    ENNReal.ofReal ((2*R)^kCon)
  let C := ‖factor‖ₑ * ((r+1 : ℕ) : ℝ≥0∞) * M^r * K
  have hC : C ≠ ⊤ := by dsimp [C,K]; finiteness
  have hMoving : Tendsto (fun L => ∫⁻ z, w L z ∂(row L (V L) - row L U).variation) l (𝓝 0) := by
    have hBound : ∀ᶠ L in l,
        (∫⁻ z, w L z ∂(row L (V L) - row L U).variation) ≤ ε L * C := by
      filter_upwards [hIncoming] with L hI
      letI : Fact (0 < T L) := ⟨hT L⟩
      letI : Fact (0 < R*T L) := ⟨mul_pos (by positivity) (hT L)⟩
      obtain ⟨coeff, hCoeff, _, hDiff⟩ := hTorus i g j hz L.property κ hκ
        (hcap.trans (min_le_right _ _)) A e u pick χ ψ keepSource anchor dirs hDirs hb hw H hEven ht root
      simp only [hUnit, enorm_one, one_mul] at hCoeff hDiff
      have hRow Y : row L Y = factor • coeff Y := by
        rw [hCoeff Y]
        exact nativePositionPlacedHistoryRow_factor _ _ _ _ _ _ _ _ _ _ _ _
      let mass (i : Fin (r+1)) (a : VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂a.variation
      have hProd (k : Fin (r+1)) :
          (∏ l, mass l (if l = k then V L l - U l else if l < k then V L l else U l)) ≤
            ε L * M^r := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ite_eq_left rfl]
        apply mul_le_mul' (hI k).2.2
        have hCard : (Finset.univ.erase k).card = r := by simp
        calc
          _ ≤ ∏ _l ∈ Finset.univ.erase k, M := by
            apply Finset.prod_le_prod'
            intro l hl
            rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
            split
            · exact (hI l).2.1
            · exact (hI l).1
          _ = M^r := by rw [Finset.prod_const, hCard]
      have hSum :
          (∑ k, ∏ l, mass l (if l = k then V L l - U l else if l < k then V L l else U l)) ≤
            ((r+1 : ℕ) : ℝ≥0∞) * (ε L * M^r) := by
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => hProd k)
      calc
        _ = ‖factor‖ₑ * ∫⁻ z, w L z ∂(coeff (V L) - coeff U).variation := by
          rw [hRow, hRow, ← smul_sub, VectorMeasure.variation_smul, lintegral_smul_measure]
          rfl
        _ ≤ ‖factor‖ₑ * (((r+1 : ℕ) : ℝ≥0∞) * (ε L * M^r) * K) :=
          mul_le_mul' le_rfl ((hDiff (V L) U).trans (mul_le_mul' hSum le_rfl))
        _ = ε L * C := by unfold C; ac_rfl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const hε (Or.inr hC)) (Eventually.of_forall fun _ => zero_le) hBound
  have hBoth := hMoving.add hFixed
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hBoth) (fun _ => zero_le)
  intro L
  change (∫⁻ z, w L z ∂(row L (V L) - ν).variation) ≤ _
  have he : row L (V L) - ν = (row L (V L) - row L U) + (row L U - ν) := by abel
  rw [he]
  exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq
    (lintegral_add_measure _ _ _)

end TiltedIsing.Impl.RG.Weak51
