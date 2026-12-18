-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedAnalyticDataProof
public import TiltedIsing.Impl.Reference.W4MarkedB1Small
public import TiltedIsing.Impl.Reference.W4MarkedFlowExactSupportUniform
public import TiltedIsing.Impl.Reference.W4UniformBulkOne
import TiltedIsing.Impl.Reference.W4DepthOneUniform
import Mathlib.Tactic

/-! # The untrimmed one-source integration step: carry part, symbol split, assembly

`Packet7W4MarkedUntrimmedStep` splits, on the strict adapted disc at conserved momenta, into

* the carry part: the label sum over the carried rows (`Sum.inl`) is the symbol of the normalized
  marked seed `J` (`markedUntrimmed_carry_hasSum`, from marked B1 and the normalization
  `JetKernel.symbol_normalize`);
* the symbol split of the marked step `J + sum' markedTerm`
  (`markedStep_symbol_of_shellControl`);
* the Wick part `Packet7W4MarkedWickLabelSum` (statement only): the label sum over the Wick rows
  (`Sum.inr`) is the sum of the symbols of the marked terms.

`packet7W4_markedUntrimmedStep_of_wickLabelSum` assembles the three. -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

section generic

variable (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
  (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- A complex scalar on one label is a scalar on its plane label term. -/
theorem planeLabelTerm_smul_label (a : I → ℂ) (N : ℕ) (ℓ : I) [IsFiniteMeasure (U ℓ).variation]
    (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ) :
    planeLabelTerm D deg col dirs (fun ℓ => a ℓ • U ℓ) N ℓ β p =
      a ℓ * planeLabelTerm D deg col dirs U N ℓ β p := by
  unfold planeLabelTerm
  by_cases h : deg ℓ = N
  · simp only [h, dite_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    unfold planeColourLeaf
    split_ifs
    · unfold planeLatticeLeaf
      rw [planeLeafSymbolTerm_smul]
      ring
    · simp
  · simp [h]

/-- Normalizing the kernel by `ζ` rescales the rows of the carried labels by `ζ⁻¹ ^ (deg / 2)`. -/
theorem hasSum_planeLabel_normalize (c : ℕ → ℂ) (ζ : ℂ) (K : JetKernel D.shell.p)
    [∀ ℓ, IsFiniteMeasure (U ℓ).variation] (d : ℕ) (β : Fin (d + 2) → Fin 4)
    (p : Fin (d + 2) → ℝ × ℝ)
    (h : HasSum (fun ℓ : I => c (d + 2) * planeLabelTerm D deg col dirs U (d + 2) ℓ β p)
      (K.symbol (d + 1) β p)) :
    HasSum (fun ℓ : I => c (d + 2) *
      planeLabelTerm D deg col dirs (fun ℓ => (ζ⁻¹ ^ (deg ℓ / 2)) • U ℓ) (d + 2) ℓ β p)
      ((K.normalize ζ).symbol (d + 1) β p) := by
  rw [JetKernel.symbol_normalize]
  have h1 := h.mul_left (ζ⁻¹ ^ ((d + 1 + 1) / 2))
  refine h1.congr_fun fun ℓ => ?_
  rw [planeLabelTerm_smul_label]
  by_cases hdeg : deg ℓ = d + 2
  · rw [hdeg]
    ring
  · rw [planeLabelTerm_of_deg_ne D deg col dirs U (d + 2) ℓ β p hdeg]
    ring

end generic

/-- **The symbol of one marked step splits.**  Under the hypotheses of
`markedStep_finiteAt_of_shellControl` the symbol of `J + sum' markedTerm` is the symbol of `J`
plus the sum of the symbols of the marked terms (finite norm at half the shell scale justifies
both the addition and the termwise sum). -/
theorem markedStep_symbol_of_shellControl [JetSamplingKernel]
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {κ ρ c₁ cΓ x m : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ (infraredScale D.shell j) c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V J : JetKernel D.shell.p) (hx : 0 ≤ x) (hm : 0 ≤ m) (hsmall : c₁ / cΓ * x ≤ 1)
    (hV : V.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x)
    (hJ : J.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal m)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
    (J.add (JetKernel.tsum (markedTerm (sourceRGIntegration D (criticalComplexShells D z true)) j
      V J))).symbol (n + 1) α q =
      J.symbol (n + 1) α q +
        ∑' a, (markedTerm (sourceRGIntegration D (criticalComplexShells D z true)) j V J a).symbol
          (n + 1) α q := by
  classical
  let A := sourceRGIntegration D (criticalComplexShells D z true)
  let s := infraredScale D.shell j
  have hs := S.scale_pos
  have hA : A.OneStepEstimate j κ ρ s c₁ cΓ jetKernelOneStepSelfConstant 0 1 :=
    S.oneStepEstimate ρ 0 1 hρ (by norm_num)
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hTerms := markedTerm_sum_normAt_lt_top_of_oneStepNormEstimate A j κ ρ s c₁ cΓ
    jetKernelOneStepSelfConstant 0 hA le_rfl hreserve hκ.le hρ hs V J x m hx hm hCs hV hJ
    (div_nonneg S.line_pos.le S.gram_pos.le) hsmall
  have hJpre : J.pretrimNorm κ ρ s < ⊤ :=
    (J.pretrimNorm_le_twice_normAt κ ρ s hρ hs).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (hJ.trans_lt ENNReal.ofReal_lt_top))
  have hJhalf : J.FiniteAt κ ρ (s / 2) :=
    lt_of_le_of_lt (J.normAt_half_le_pretrimNorm κ ρ s hκ.le hs.le) hJpre
  have hSeries : (JetKernel.tsum (fun a => markedTerm A j V J a)).FiniteAt κ ρ (s / 2) :=
    lt_of_le_of_lt (JetKernel.tsum_normAt_le (fun a => markedTerm A j V J a) κ ρ (s / 2)) hTerms
  rw [hJhalf.symbol_add hSeries hκ.le hρ (half_pos hs) n α q,
    JetKernel.symbol_tsum_of_sum_normAt_lt_top _ hκ.le hρ (half_pos hs) hTerms n α q]

section sumlabels

variable {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (D : AdaptedInfraredCutoffData)
  (M : (l : I 1 ⊕ NativePositionMarkedWickIndex labels) →
    VectorMeasure ((Fin (nativePositionMarkedUntrimmedDegree labels l) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The plane label term of a carried label of the untrimmed one-source family is the plane label
term of the carried family. -/
theorem planeLabelTerm_untrimmed_inl (N : ℕ) (l : I 1) (β : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) :
    planeLabelTerm D (nativePositionMarkedUntrimmedDegree labels)
      (nativePositionMarkedUntrimmedColors labels) (nativePositionMarkedUntrimmedDirections labels)
      M N (Sum.inl l) β p =
    planeLabelTerm D (labels.degree 1) (labels.colors 1) (labels.directions 1)
      (fun l => M (Sum.inl l)) N l β p := by
  unfold planeLabelTerm
  rfl

end sumlabels

section assembly

/-- A nonzero scalar multiple of a vector measure has finite variation only if the measure does. -/
theorem isFiniteMeasure_variation_of_smul {X : Type*} [MeasurableSpace X] (t : ℂ) (ht : t ≠ 0)
    (V : VectorMeasure X ℂ) (h : IsFiniteMeasure (t • V).variation) :
    IsFiniteMeasure V.variation := by
  refine ⟨?_⟩
  have h1 := h.measure_univ_lt_top
  rw [VectorMeasure.variation_smul] at h1
  simp only [Measure.smul_apply, smul_eq_mul] at h1
  have h2 : (‖t‖₊ : ℝ≥0∞) ≠ 0 := by simpa using ht
  rcases ENNReal.mul_lt_top_iff.mp h1 with ⟨-, h3⟩ | h3 | h3
  · exact h3
  · exact absurd h3 (by simpa using h2)
  · have h4 : V = 0 := by simpa using h3
    subst h4
    simp

/-- The statement of the Wick part of the untrimmed marked step (**statement only**): on the strict
adapted disc at conserved momenta, the label sum over the Wick rows of the combined plane seed,
with the marked vertex at the root and rescaled by the outgoing density `b₀`, is the sum of the
symbols of the marked terms of the first step. -/
@[expose] def Packet7W4MarkedWickLabelSum (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) : Prop :=
  let D := packet7C3SelectedChart P i
  let B := Packet7W1SelectedCombinedBase D 1
  let b₀ := packet7C3ComplexOutgoingDensity D g 0 1
  let U := packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)
  let A := sourceRGIntegration D
    (criticalComplexShells D (packet7C3SelectedNativeRatios D g) true)
  let J := (markedUVRaw D g 1).normalize (nativeDivisor D g 0)
  ∀ (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ),
    (∀ k, momentumNorm (D.A (p k)) < 2 * infraredScale D.shell 0) →
    (∑ k, infraredPhysicalMomenta D.shell.p β p k = 0) →
    HasSum (fun a : NativePositionMarkedWickIndex B.2 =>
      (packet7C3SeedPhysicalFactor D (d + 2) : ℂ) *
        planeLabelTerm D (nativePositionMarkedUntrimmedDegree B.2)
          (nativePositionMarkedUntrimmedColors B.2) (nativePositionMarkedUntrimmedDirections B.2)
          (markedPush (nativePositionMarkedUntrimmedDegree B.2)
            (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows B.2 D g 0 U ℓ)) (d + 2)
          (Sum.inr a) β p)
      (∑' m : MarkIx A 0,
        (markedTerm A 0 (bulk D (selectedOrdinaryUVEndpoint P i) g 0) J m).symbol (d + 1) β p)

/-- The symbol split of the first marked step at the selected data: the symbol of
`markedFlow … 1` is the symbol of the normalized marked seed plus the sum of the symbols of the
marked terms.  It follows from `markedStep_symbol_of_shellControl` and the shell-zero inputs of
`markedFlow_one_finiteAt_of_shellBounds`. -/
@[expose] def Packet7W4MarkedStepSymbolSplit (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) : Prop :=
  let D := packet7C3SelectedChart P i
  let A := sourceRGIntegration D
    (criticalComplexShells D (packet7C3SelectedNativeRatios D g) true)
  let J := (markedUVRaw D g 1).normalize (nativeDivisor D g 0)
  ∀ (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ),
    (markedFlow D (selectedOrdinaryUVEndpoint P i) (markedUVRaw D) g 1 1).symbol (d + 1) β p =
      J.symbol (d + 1) β p +
        ∑' m : MarkIx A 0,
          (markedTerm A 0 (bulk D (selectedOrdinaryUVEndpoint P i) g 0) J m).symbol (d + 1) β p

/-- **(a) from the Wick part** (conditional helper, not the source statement).  Marked B1 gives
the carry part, the symbol split gives the total, and the Wick part is `hW`; `hsize` supplies the
finiteness of the carried rows and `hδ` the invertibility of the divisor. -/
theorem packet7W4_markedUntrimmedStep_of_wickLabelSum (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    (hδ : nativeDivisor (packet7C3SelectedChart P i) g 0 ≠ 0)
    (hB1 : Packet7W4MarkedB1 P i g)
    (hsize : PlaneLabelSizeData (packet7C3SelectedChart P i)
      (nativePositionMarkedUntrimmedDegree (Packet7W1SelectedCombinedBase
        (packet7C3SelectedChart P i) 1).2)
      (nativePositionMarkedUntrimmedDirections (Packet7W1SelectedCombinedBase
        (packet7C3SelectedChart P i) 1).2)
      (markedPush (nativePositionMarkedUntrimmedDegree (Packet7W1SelectedCombinedBase
        (packet7C3SelectedChart P i) 1).2)
        (fun ℓ => packet7C3ComplexOutgoingDensity (packet7C3SelectedChart P i) g 0 1 •
          nativePositionMarkedUntrimmedRows (Packet7W1SelectedCombinedBase
            (packet7C3SelectedChart P i) 1).2 (packet7C3SelectedChart P i) g 0
            (packet7W1SelectedCombinedPlaneSeed (packet7C3SelectedChart P i) g 1
              (packet7W4OrdinaryZeroWords P i g)) ℓ))
      (2 * infraredScale (packet7C3SelectedChart P i).shell 0))
    (hsplit : Packet7W4MarkedStepSymbolSplit P i g) (hW : Packet7W4MarkedWickLabelSum P i g) :
    Packet7W4MarkedUntrimmedStep P i g := by
  classical
  unfold Packet7W4MarkedUntrimmedStep
  intro D B b₀ U
  unfold PlaneLeafSymbolInv
  intro d β p hp hcons
  let ζ := nativeDivisor D g 0
  let c : ℕ → ℂ := fun n => (packet7C3SeedPhysicalFactor D n : ℂ)
  let M : (l : B.1 1) → VectorMeasure ((Fin (B.2.degree 1 l) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
    fun l => (b₀ • U 1 l).map (fermionRestrict (B.2.degree 1 l) 1)
  have hfam : ∀ l : B.1 1,
      markedPush (nativePositionMarkedUntrimmedDegree B.2)
        (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows B.2 D g 0 U ℓ) (Sum.inl l) =
      (ζ⁻¹ ^ (B.2.degree 1 l / 2)) • M l := by
    intro l
    change (b₀ • ((ζ⁻¹ ^ (B.2.degree 1 l / 2)) • U 1 l)).map (fermionRestrict (B.2.degree 1 l) 1) =
      (ζ⁻¹ ^ (B.2.degree 1 l / 2)) • (b₀ • U 1 l).map (fermionRestrict (B.2.degree 1 l) 1)
    rw [smul_comm, VectorMeasure.map_smul]
  have hfinM : ∀ l, IsFiniteMeasure (M l).variation := fun l =>
    isFiniteMeasure_variation_of_smul (ζ⁻¹ ^ (B.2.degree 1 l / 2)) (pow_ne_zero _ (inv_ne_zero hδ))
      (M l) (by rw [← hfam l]; exact hsize.1 (Sum.inl l))
  have hcar : HasSum (fun l : B.1 1 => c (d + 2) *
      planeLabelTerm D (B.2.degree 1) (B.2.colors 1) (B.2.directions 1) M (d + 2) l β p)
      ((markedFlow D (selectedOrdinaryUVEndpoint P i) (markedUVRaw D) g 1 0).symbol (d + 1) β p) :=
    hB1 d β p hp hcons
  have hcar' := hasSum_planeLabel_normalize D (B.2.degree 1) (B.2.colors 1) (B.2.directions 1) M c
    ζ _ d β p hcar
  have hcarry : HasSum (fun l : B.1 1 => c (d + 2) *
      planeLabelTerm D (nativePositionMarkedUntrimmedDegree B.2)
        (nativePositionMarkedUntrimmedColors B.2) (nativePositionMarkedUntrimmedDirections B.2)
        (markedPush (nativePositionMarkedUntrimmedDegree B.2)
          (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows B.2 D g 0 U ℓ)) (d + 2) (Sum.inl l) β p)
      (((markedUVRaw D g 1).normalize ζ).symbol (d + 1) β p) := by
    refine hcar'.congr_fun fun l => ?_
    have hf : (fun l : B.1 1 => markedPush (nativePositionMarkedUntrimmedDegree B.2)
        (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows B.2 D g 0 U ℓ) (Sum.inl l)) =
        fun l => (ζ⁻¹ ^ (B.2.degree 1 l / 2)) • M l := funext hfam
    rw [planeLabelTerm_untrimmed_inl B.2 D _ (d + 2) l β p]
    rw [hf]
  have hs := hsplit d β p
  rw [hs]
  exact HasSum.sum hcarry (hW d β p hp hcons)

/-- **(a) on small members, from the Wick part** (conditional helper, not the source statement;
the hypothesis `hWick` is the Wick part `Packet7W4MarkedWickLabelSum` on a coupling disc chosen
before the chart).  Marked B1 (`packet7W4_markedB1_small`), the size data of the untrimmed rows
(`packet7W4MarkedUntrimmedSizeData_small`) and the shell-zero caps of
`packet7W4_markedFlowOneFinite_small` supply the rest: below a quartic guard and a coupling
radius chosen before the chart, `Packet7W4MarkedUntrimmedStep P i g` holds. -/
theorem packet7W4_markedUntrimmedStep_small_of_wickLabelSum (support : ℝ) (hsupport : 0 < support)
    (hWick : ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ r : ℝ, 0 < r ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
        Packet7W4MarkedWickLabelSum P i g) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x})
      (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
          ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ ε →
          Packet7W4MarkedUntrimmedStep P i g := by
  classical
  obtain ⟨SW, hSW, HW⟩ := hWick
  obtain ⟨SB, hSB, HB⟩ := packet7W4_markedB1_small support
  refine ⟨min SW SB, lt_min hSW hSB, fun W s b P hs => ?_⟩
  obtain ⟨rW, hrW, hW⟩ := HW W s b P (hs.trans (min_le_left _ _))
  obtain ⟨RB, hRB, hB⟩ := HB W s b P (hs.trans (min_le_right _ _))
  obtain ⟨rS, hrS, hS⟩ := packet7W4MarkedUntrimmedSizeData_small P
  obtain ⟨c₁, cΓ, hc₁, hcΓ, HM⟩ := packet7W4_bulkOne_shellBounds_uniform P
  have hρ : 0 < 16 * Real.sqrt cΓ + 1 := by positivity
  obtain ⟨η, hη, HM'⟩ := HM (16 * Real.sqrt cΓ + 1) le_rfl
  obtain ⟨ηm, d, M, hηm, hd, hM, hJ⟩ :=
    markedUVRaw_normalize_normAt_le_uniform P hsupport (16 * Real.sqrt cΓ + 1) hρ
  have hκ : 0 < min η ηm := lt_min hη hηm
  obtain ⟨ε, r, hε, hr, hreserve, HM''⟩ := HM' (min η ηm) hκ (min_le_left _ _)
  obtain ⟨r₅, hr₅, h₅⟩ := packet7W4_selectedNativeRatios_one_le_uniform P
  refine ⟨ε, min r (min d (min r₅ (min rW (min RB rS)))), hε,
    lt_min hr (lt_min hd (lt_min hr₅ (lt_min hrW (lt_min hRB hrS)))), fun i g hg hq => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff] at hg
  obtain ⟨hg₁, hg₂, hg₃, hg₄, hg₅, hg₆⟩ := hg
  obtain ⟨x, hx, hsmall, hrat, hSh, hV⟩ :=
    HM'' i g (mem_ball_zero_iff.mpr hg₁) hq (h₅ i g hg₃)
  have hδ : nativeDivisor (packet7C3SelectedChart P i) g 0 ≠ 0 := by
    have h0 := hrat 0 zero_le_one
    intro h
    have h1 : packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0 = -1 := by
      have h2 : nativeDivisor (packet7C3SelectedChart P i) g 0 =
          1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0 := rfl
      rw [h2] at h
      linear_combination h
    rw [h1] at h0
    simp at h0
  have hsplit : Packet7W4MarkedStepSymbolSplit P i g := by
    unfold Packet7W4MarkedStepSymbolSplit
    intro D A J d' β p
    obtain ⟨T⟩ := hSh 0 zero_le_one
    letI : JetSamplingKernel := jetF54SamplingKernel D
    exact markedStep_symbol_of_shellControl D (packet7C3SelectedNativeRatios D g) 0 hκ hρ T
      (by simpa using hreserve 1 (by simp)) (bulk D (fun z => selectedOrdinaryUVEndpoint P i z) g 0)
      J hx hM hsmall (hV 0 zero_le_one)
      (hJ 1 i (min η ηm) hκ.le (min_le_right _ _) g (mem_ball_zero_iff.mpr hg₂)) d' β p
  exact packet7W4_markedUntrimmedStep_of_wickLabelSum P i g hδ (hB i g hg₅.le)
    (hS i g hg₆ _) hsplit (hW i g hg₄)

end assembly

end TiltedIsing.Impl.Reference.Packet7R1
