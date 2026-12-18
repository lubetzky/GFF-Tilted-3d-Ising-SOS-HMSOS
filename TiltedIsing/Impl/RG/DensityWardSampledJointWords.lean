-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUVJointWeightedRead
import TiltedIsing.Impl.RG.DensityTransferUVJointMaskedSeed
public import TiltedIsing.Impl.RG.DensityWardJointTransferSeed
public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackTerminal
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackTerminal
import TiltedIsing.Impl.RG.DensityTransferJointSeedPropagation
import TiltedIsing.Impl.Reference.PositionMaskedReads
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Metric Set
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow TwoRun PlaneContract
open scoped ENNReal Topology

/-- The actual Ward joint mark at depth zero has the signed masked read
of the two-source words converging to their plane counterparts. The
same words have the joint degree budget. Area factors in the two
calibrations cancel those of the UV insertions. -/
theorem selectedWardSampledJointWords_weightedMaskedRead_and_steinerLimit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 0 < a) :
    ∃ (r κ κp : ℝ) (B : ℝ≥0∞), 0 < r ∧ 0 < κ ∧ 0 < κp ∧ B ≠ ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let I := Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, Fin f.val → Bool × Bool
      ∀ g ∈ ball (0 : ℂ) r, ∀ w₁ w₂ : ℤˣ,
      ∃ (U : (l : I) → {T : ℝ // 1 ≤ T} → VectorMeasure ((Fin l.1.val ⊕ Fin 2) → ℝ × ℝ) ℂ)
        (V : (l : I) → VectorMeasure ((Fin l.1.val ⊕ Fin 2) → ℝ × ℝ) ℂ),
      (∀ l, Tendsto (fun L : ℝ => if h : 1 ≤ c/2*L then
        letI : Fact (0 < c/2*L) := ⟨zero_lt_one.trans_le h⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (c/2*L) κp x ∂
          (U l ⟨max 1 (c/2*L), le_max_left _ _⟩ - V l).variation else 0) atTop (𝓝 0)) ∧
      (∀ T : {T : ℝ // 1 ≤ T},
        letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
        (∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then ENNReal.ofReal (a^f) * ∑ β, ∫⁻ x,
          referenceUV_torusSteinerWeight T.val κ x ∂(U ⟨⟨f,hf⟩,β⟩ T).variation else 0) ≤ B) ∧
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (hSide : 1 ≤ c/2*L),
        let window : Window := ⟨D, L, hL, 0⟩
        let Q := nativeReceivingLowModeProjection c L 0
        let G := packet7C3Parameters D
        let a (n p : ℤ × ℤ) := if p = n then (G.Z : ℂ)⁻¹ else 0
        let A (n : ℤ × ℤ) := (packet7C3WardAbsorbedMarks D g L w₁ w₂ (a n) (a (-n)) 0).2.2
        let C : ℂ := 2 * (((c/2 : ℝ) : ℂ) * G.sqrtDisc)⁻¹ ^ 2 * (G.Z : ℂ)⁻¹ ^ 2 *
          (packet7C3WardInitialDensity D g w₁)⁻¹ * (packet7C3WardInitialDensity D g w₂)⁻¹
        ∀ n, scalarPart (A n) = 0 ∧ parityMap _ (A n) = A n ∧
          ∀ u, HasSum (fun l => (basis _).coord u (Q (C •
            finiteWindowTransferWord window l.2 (fun _ => []) ![n,-n] (U l ⟨c/2*L,hSide⟩))))
            ((basis _).coord u (Q (A n))) := by
  let lo := s.val / (4 * (1 + b * s.val))
  have hlo : 0 < lo := by unfold lo; positivity [s.property, P.hb]
  let K := Icc lo (1/2)
  have hK : K ⊆ Ioi 0 := fun _ hz => hlo.trans_le hz.1
  obtain ⟨κ, κp, γ, hκ, hκp, hγ, B, hB, hWords⟩ :=
    nativeUVJointCentered_weightedWords_and_cutoffRead_on_compact K isCompact_Icc hK a ha
  obtain ⟨d, hd, hWard⟩ := selectedWardUV_oppositeTransfer_jointCutoffLimit P
  refine ⟨min d (s.val^2 * γ), κ, κp, B, lt_min hd (mul_pos (pow_pos s.property _) hγ),
    hκ, hκp, hB, ?_⟩
  intro i D c I g hg w₁ w₂
  have hDisc : s.val^2 ≤ ‖((packet7C3Parameters D).discriminant : ℂ)‖ := by
    calc
      _ ≤ (packet7C3Parameters D).sqrtDisc^2 :=
        pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) 2
      _ = (packet7C3Parameters D).discriminant := (packet7C3Parameters D).sqrtDisc_sq
      _ = _ := ((Complex.norm_real _).trans
        (Real.norm_of_nonneg (packet7C3Parameters D).discriminant_pos.le)).symm
  have hNorm : ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ := by
    rw [norm_div, div_lt_iff₀ ((pow_pos s.property _).trans_le hDisc)]
    calc
      ‖g‖ < s.val^2 * γ := (mem_ball_zero_iff.mp hg).trans_le (min_le_right ..)
      _ ≤ γ * ‖((packet7C3Parameters D).discriminant : ℂ)‖ := by
        rw [mul_comm (s.val^2) γ]
        exact mul_le_mul_of_nonneg_left hDisc hγ.le
  obtain ⟨U, V, hVolume, hBudget, hRead⟩ := hWords D
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2 g hNorm ![w₁,w₂]
  refine ⟨fun l => U l.1.val l.1.property l.2, fun l => V l.1.val l.1.property l.2,
    fun l => hVolume l.1.val l.1.property l.2, hBudget, ?_⟩
  filter_upwards [hWard i g (ball_subset_ball (min_le_left ..) hg) w₁ w₂] with L hWardL
  intro hL hSide window Q G a A C n
  obtain ⟨H, hH⟩ := hWardL
  obtain ⟨hScalar, hParity, hLim, hCal⟩ := hH (-n)
  simp only [neg_neg] at hCal hLim
  let T := c/2*L
  let B₀ : ℂ := ((L : ℂ)^2)⁻¹ * (G.Z : ℂ)⁻¹
  let C₀ : ℂ := (c/2 : ℝ) * (L : ℂ)^2 / ((G.sqrtDisc : ℂ) * (T : ℂ)^2)
  have hMasked := nativeUVJointCentered_masked_hasSum_of_transferRead window g (C₀^2 * 2 * B₀^2)
    ![w₁,w₂] ![n,-n] (H (-n)) hScalar hParity (fun f hf β => U f hf β ⟨T,hSide⟩)
    (by simpa using hLim) (fun u hu => hRead L hL hSide ![n,-n] u hu)
  let K := ((L : ℂ)^2 * (packet7C3WardInitialDensity D g w₁)⁻¹) *
    ((L : ℂ)^2 * (packet7C3WardInitialDensity D g w₂)⁻¹)
  have hA : A n = K • H (-n) := by
    simpa only [A, a, G, K] using hCal
  refine ⟨by simp only [hA, map_smul, hScalar, smul_zero], ?_, ?_⟩
  · rw [hA, map_smul]
    exact congrArg (fun Z => K • Z) hParity
  intro u
  have hCoeff :
      K * ((((c/2 : ℝ) : ℂ) * (L : ℂ)^2 /
        ((G.sqrtDisc : ℂ) * ((c/2*L : ℝ) : ℂ)^2))^2 * 2 *
        (((L : ℂ)^2)⁻¹ * (G.Z : ℂ)⁻¹)^2) = C := by
    have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hc' : ((c/2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (packet7InitialRadius_half_pos D).ne'
    have hG : (G.sqrtDisc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.sqrtDisc_pos.ne'
    simp only [K, C, Complex.ofReal_mul]
    field_simp
    <;> ring
  let word (l : I) := finiteWindowTransferWord window l.2 (fun _ => []) ![n,-n]
    (U l.1.val l.1.property l.2 ⟨T,hSide⟩)
  let read (Z : Alg (irDim c L)) := (basis (irDim c L)).coord u (Q Z)
  have hS : HasSum (fun l : I => K * read ((C₀^2 * 2 * B₀^2) • word l))
      (K * read (H (-n))) := (hMasked u).const_smul K
  have hC : K * (C₀^2 * 2 * B₀^2) = C := hCoeff
  change HasSum (fun l : I => read (C • word l)) (read (A n))
  have hReadScale : read (K • H (-n)) = K * read (H (-n)) := by
    simp only [read, map_smul, smul_eq_mul]
  rw [hA, hReadScale]
  refine hS.congr_fun fun l => ?_
  simp only [read, map_smul, smul_eq_mul]
  rw [← hC, mul_assoc]

/-- The actual Ward joint mark at depth zero has the signed masked read
of the two-source words converging to their plane counterparts. The
area factors in its two calibrations cancel those of the UV insertions. -/
theorem selectedWardSampledJointWords_maskedRead_and_steinerLimit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 0 < a) :
    ∃ r > 0, ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let I := Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, Fin f.val → Bool × Bool
      ∃ κ > 0, ∀ g ∈ ball (0 : ℂ) r, ∀ w₁ w₂ : ℤˣ,
      ∃ (U : (l : I) → {T : ℝ // 1 ≤ T} → VectorMeasure ((Fin l.1.val ⊕ Fin 2) → ℝ × ℝ) ℂ)
        (V : (l : I) → VectorMeasure ((Fin l.1.val ⊕ Fin 2) → ℝ × ℝ) ℂ),
      (∀ l, Tendsto (fun L : ℝ => if h : 1 ≤ c/2*L then
        letI : Fact (0 < c/2*L) := ⟨zero_lt_one.trans_le h⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (c/2*L) κ x ∂
          (U l ⟨max 1 (c/2*L), le_max_left _ _⟩ - V l).variation else 0) atTop (𝓝 0)) ∧
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (hSide : 1 ≤ c/2*L),
        let window : Window := ⟨D, L, hL, 0⟩
        let Q := nativeReceivingLowModeProjection c L 0
        let G := packet7C3Parameters D
        let a (n p : ℤ × ℤ) := if p = n then (G.Z : ℂ)⁻¹ else 0
        let A (n : ℤ × ℤ) := (packet7C3WardAbsorbedMarks D g L w₁ w₂ (a n) (a (-n)) 0).2.2
        let C : ℂ := 2 * (((c/2 : ℝ) : ℂ) * G.sqrtDisc)⁻¹ ^ 2 * (G.Z : ℂ)⁻¹ ^ 2 *
          (packet7C3WardInitialDensity D g w₁)⁻¹ * (packet7C3WardInitialDensity D g w₂)⁻¹
        ∀ n, scalarPart (A n) = 0 ∧ parityMap _ (A n) = A n ∧
          ∀ u, HasSum (fun l => (basis _).coord u (Q (C •
            finiteWindowTransferWord window l.2 (fun _ => []) ![n,-n] (U l ⟨c/2*L,hSide⟩))))
            ((basis _).coord u (Q (A n))) := by
  obtain ⟨r, κ, κp, B, hr, hκ, hκp, hB, h⟩ :=
    selectedWardSampledJointWords_weightedMaskedRead_and_steinerLimit P a ha
  refine ⟨r, hr, fun i => ⟨κp, hκp, ?_⟩⟩
  intro g hg w₁ w₂
  obtain ⟨U, V, hVolume, _, hRead⟩ := h i g hg w₁ w₂
  exact ⟨U, V, hVolume, hRead⟩

/-- The joint UV words can be propagated separately before taking the
inverse-area shell read. This keeps the signed sum at the initial column. -/
theorem wardJointSeed_terminal_hasSum_of_maskedWords
    {I : Type*} (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (H Y : Alg (irDim (packet7InitialRadius D) L))
    (row : I → Alg (irDim (packet7InitialRadius D) L))
    (hVac : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L
    let advance := sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j
    let read := earlierJoinTerminalRead D g L j Y
    (∀ u, HasSum (fun l => (basis _).coord u (Q 0 (row l))) ((basis _).coord u (Q 0 H))) →
    HasSum (fun l => read (advance (row l))) (read (advance H)) := by
  intro c Q advance read hRead
  have hRows := nativeReceivingJointSeed_evolution_masked_hasSum D g L 0 row H hRead j (Nat.zero_le j)
  have hMask Z : read (Q j Z) = read Z := earlierJoinTerminalRead_mask D g L j Y hVac Z
  have h := hasSum_maskedRead_of_maskedCoordinates c L j (advance ∘ row) (advance H)
    (fun u hu => by
      have hRow := hRows u
      change HasSum (fun l => (basis (irDim c L)).coord u (Q j (advance (row l))))
        ((basis (irDim c L)).coord u (Q j (advance H))) at hRow
      change HasSum (fun l => (basis (irDim c L)).coord u (advance (row l)))
        ((basis (irDim c L)).coord u (advance H))
      rw [← hu (advance H)]
      exact hRow.congr_fun (fun l => (hu (advance (row l))).symm)) read hMask
  rwa [hMask] at h

end TiltedIsing.Impl.Reference.Packet7R1
