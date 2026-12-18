-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPlaneSeedAndStep
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedRunningContacts
import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedCutoffLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedPeriodTrimLimit
import TiltedIsing.Impl.RG.SelectedPreparedWordLimit
import TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout

/-! # Cutoff convergence of normalized grouped Taylor branches -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The fixed-period Taylor branch and the outgoing field division
preserve convergence in total variation of the untrimmed cut. -/
theorem nativePositionTrimBranch_cutoff_tendsto_of_etvDist
    {α : Type*} {l : Filter α} {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (hf : 0 < f) (b : trim.Branch)
    (T R κ : ℝ) (hT : 0 < T) (hR : 0 < R) (hκ : 0 < κ)
    (U : α → VM f m) (V : VM f m)
    [∀ t, IsFiniteMeasure (U t).variation] [IsFiniteMeasure V.variation]
    (hUV : Tendsto (fun t => VectorMeasure.etvDist (U t) V) l (𝓝 0))
    (a : α → ℂ) (a₀ : ℂ) (ha : Tendsto a l (𝓝 a₀)) (ha₀ : 1 + a₀ ≠ 0) :
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let G := nativePositionTrimGeometryT T R hR
    Tendsto (fun t => VectorMeasure.etvDist
      (((1 + a t)⁻¹ ^ (f/2)) • trim.measure G (U t) b)
      (((1 + a₀)⁻¹ ^ (f/2)) • trim.measure G V b)) l (𝓝 0) := by
  intro G
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  letI : Nonempty (Slots f m) := ⟨.inl ⟨0,hf⟩⟩
  obtain ⟨B, _, hB⟩ := referencePlanar_torusSteinerWeight_bounded (I := Slots f m) (R*T) κ
  let W (x : Pos f m) := referenceUV_torusSteinerWeight (R*T) κ (R • x)
  let A t := trim.measure G (U t) b
  let A₀ := trim.measure G V b
  have hBound (ν : VM f m) :
      (∫⁻ x, W x ∂ν.variation) ≤ ENNReal.ofReal B * ν.variation Set.univ :=
    (lintegral_mono fun x => hB (R • x)).trans_eq (lintegral_const _)
  obtain ⟨C, hC, hBranch⟩ := trim.fixedPeriod_weightedDifference_le hf b T κ R hR hκ
  have hRaw : Tendsto (fun t => VectorMeasure.etvDist (A t) A₀) l (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hUV
      (Or.inr (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top : C * ENNReal.ofReal B ≠ ⊤))
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
    intro t
    have hTrim := hBranch (U t) V
      ((hBound _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))
      ((hBound _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))
    change (A t - A₀).variation Set.univ ≤ _
    rw [← lintegral_one]
    refine ((lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le
      ((R/2)*T) κ hκ.le ((R/2) • x)).trans hTrim).trans ?_
    change C * (∫⁻ x, W x ∂(U t - V).variation) ≤
      C * ENNReal.ofReal B * (U t - V).variation Set.univ
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (hBound _)
  letI : IsFiniteMeasure A₀.variation := trim.measure_isFiniteMeasure_T b hf T κ R hR hκ V
    ((hBound V).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))
  have hFinite : A₀.variation Set.univ ≠ ⊤ := (measure_lt_top _ _).ne
  simpa only [VectorMeasure.dirac_zero, sub_zero, lintegral_one, VectorMeasure.etvDist] using
    preparedWord_weightedVariation_tendsto_of_ratio_and_contact (fun _ _ => 1) (0 : Pos f m)
      A A₀ a (fun _ => 0) a₀ 0 f ha ha₀ tendsto_const_nhds
      (by simpa only [lintegral_one, VectorMeasure.etvDist] using hRaw) hFinite ENNReal.one_ne_top
      (.of_forall fun _ => by simp only [lintegral_one, le_refl, and_self])

/-- Each normalized grouped Taylor branch retains the same ordered cut
and allocation through the fixed-period limit of the prepared words. -/
theorem finiteWindowGroupedTrimBranch_cutoff_tendsto_of_words
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (g : ℝ) (j : ℕ)
    (κ : ℝ) (hκ : 0 < κ) {r : ℕ} (p : FiniteWindowGroupedCutIndex r)
    {m : ℕ} (hm : m ≤ 2) (col : Fin m → Fin 3) (alloc : Fin m → Fin (r+1))
    (z₀ a₀ : ℂ) (hz₀ : ‖z₀‖ < 1/2) (ha₀ : 1 + a₀ ≠ 0)
    (U : ℕ → SelectedPlaneWords) (V : SelectedPlaneWords) :
    let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
    let T := packet7InitialRadius D/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hL
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let K := finiteWindowGroupedCut p.1 p.2
    let d (i : Fin (r+1)) := selectedPlaneDirections ∘ (p.1 i).2
    let keep := finiteWindowAllocationSlots alloc
    let Y (W : SelectedPlaneWords) (i : Fin (r+1)) :=
      W (p.1 i).1.val (finiteWindowAllocationDegree alloc i) (p.1 i).2
        (fun l => col (keep.symm ⟨i,l⟩))
    let ν (z : ℂ) (W : SelectedPlaneWords) := K.coefficient
      (selectedTorusGeometryAtRatio D z j L) 0 d keep (Y W) (fun _ => 1) ((r+1 : ℂ)⁻¹)
    let trim := nativePositionTrimOfPositiveAtMostTwo (K.directions d)
        K.degree_even K.degree_pos hm
    let G := nativePositionTrimGeometryT T R hR
    Tendsto (fun N => zAt (w N) g j) atTop (𝓝 z₀) →
    Tendsto (fun N => zAt (w N) g (j+1)) atTop (𝓝 a₀) →
    (∀ N i, IsFiniteMeasure (Y (U N) i).variation) →
    (∀ i, IsFiniteMeasure (Y V i).variation) →
    (∀ N, IsFiniteMeasure (ν (zAt (w N) g j) (U N)).variation) →
    IsFiniteMeasure (ν z₀ V).variation →
    (∀ i, Tendsto (fun N => VectorMeasure.etvDist (Y (U N) i) (Y V i)) atTop (𝓝 0)) →
    ∀ b : trim.Branch,
      Tendsto (fun N => VectorMeasure.etvDist
        (((1 + zAt (w N) g (j+1))⁻¹ ^ (K.degree/2)) •
          trim.measure G (ν (zAt (w N) g j) (U N)) b)
        (((1 + a₀)⁻¹ ^ (K.degree/2)) • trim.measure G (ν z₀ V) b)) atTop (𝓝 0) := by
  intro w T R hT hR K d keep Y ν trim G hz hζ hUf hVf hUν hVν hUV b
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : ∀ N i, IsFiniteMeasure ((Y ∘ U) N i).variation := hUf
  letI : ∀ i, IsFiniteMeasure (Y V i).variation := hVf
  letI : ∀ N, IsFiniteMeasure (ν (zAt (w N) g j) (U N)).variation := hUν
  letI : IsFiniteMeasure (ν z₀ V).variation := hVν
  have hCut : Tendsto (fun N => VectorMeasure.etvDist (ν (zAt (w N) g j) (U N)) (ν z₀ V))
      atTop (𝓝 0) :=
    finiteWindowRetainedCut_etvDist_tendsto_of_cutoff_and_ratio D hL j
      (fun N => zAt (w N) g j) z₀ hz₀ hz K 0 d keep ((r+1 : ℂ)⁻¹) (Y ∘ U) (Y V) hUV
  exact nativePositionTrimBranch_cutoff_tendsto_of_etvDist trim K.degree_pos b
    T R κ hT hR hκ (fun N => ν (zAt (w N) g j) (U N)) (ν z₀ V) hCut
    (fun N => zAt (w N) g (j+1)) a₀ hζ ha₀

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
