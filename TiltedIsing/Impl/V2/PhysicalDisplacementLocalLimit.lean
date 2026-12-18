-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.PhysicalDisplacement
import TiltedIsing.Impl.V2.PhysicalLocalLimitIdentification
import TiltedIsing.Impl.V2.LocalFieldRealization
import TiltedIsing.Impl.V2.LocalFieldTightBall
import TiltedIsing.Impl.V2.PinnedModeFidi
import all TiltedIsing.Impl.V2.PinnedWindowEnergyWeighted
import all TiltedIsing.Impl.V2.LocalFieldFourier
import all TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiCommonLift
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Local Sobolev convergence under common-lift reconstruction -/

public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Set Function Topology TiltedIsing.V2 TiltedIsing.Impl.Lozenge
open scoped ENNReal ContDiff

local notation "Height" => (ℤ × ℤ → ℤ)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mode" => ((ℤ × ℤ) × Bool)
local notation "Window" => lp (fun _ : Mode => ℝ) 2

noncomputable section

local instance (priority := high) : MeasurableSpace Window := borel _
local instance : BorelSpace Window := ⟨rfl⟩

private theorem displacementWindow_tendstoInMeasure (ν : ProbabilityMeasure Height) {s : ℝ}
    (hs : 0 < s) (Z : ℕ+ → Height → Window) (hZ : ∀ k, Measurable (Z k))
    (a : ℕ+ → Mode → Height → ℝ) (ha : ∀ k i R, Z k R i = modeWeight s i.1 * a k i R)
    (hcoord : ∀ i, TendstoInMeasure (ν : Measure Height) (fun k R => a k i R) atTop (fun _ => 0))
    {C : ℝ} (hC : ∀ k, (∫⁻ R, ∑' i, ENNReal.ofReal ((a k i R) ^ 2) ∂(ν : Measure Height))
      ≤ ENNReal.ofReal C) :
    TendstoInMeasure (ν : Measure Height) Z atTop (fun _ => 0) := by
  classical
  let E (z : Window) := ∑' i : Mode, ENNReal.ofReal ((z i / modeWeight s i.1) ^ 2)
  have hE : Measurable E := by
    apply Measurable.tsum
    intro i
    exact (((lp.evalCLM ℝ (fun _ : Mode => ℝ) 2 i).continuous.div_const _).pow 2).measurable
      |>.ennreal_ofReal
  have hw (i : Mode) : 0 < modeWeight s i.1 := by unfold modeWeight; positivity
  have hEZ (k : ℕ+) :
      (∫⁻ R, E (Z k R) ∂(ν : Measure Height)) ≤ ENNReal.ofReal C := by
    simpa only [E, ha, mul_div_cancel_left₀ _ (hw _).ne'] using hC k
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp only [sub_zero]
  apply tendsto_order.2
  refine ⟨fun b hb => (not_lt_zero hb).elim, fun δ hδ => ?_⟩
  obtain ⟨η, hη, hηδ⟩ := exists_between hδ
  let θ := η / 2
  have hθ : 0 < θ := ENNReal.half_pos hη.ne'
  -- The weighted balls are compact because the mode weights vanish at infinity.
  obtain ⟨d, hd, hdθ⟩ : ∃ d : ℝ, 0 < d ∧ ENNReal.ofReal d < θ := by
    obtain ⟨r, hr, hrρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hθ
    exact ⟨r, by exact_mod_cast hr, by simpa using hrρ⟩
  let M := max 1 C / d
  have hM : 0 < M := div_pos (zero_lt_one.trans_le (le_max_left _ _)) hd
  let K := {z : Window | E z ≤ ENNReal.ofReal M}
  have hK : IsCompact K := isCompact_weightedBall hs M
  have htail (k : ℕ+) : (ν : Measure Height) ((Z k) ⁻¹' Kᶜ) ≤ ENNReal.ofReal d := by
    have hsubset : (Z k) ⁻¹' Kᶜ ⊆ {R | ENNReal.ofReal M ≤ E (Z k R)} := by
      intro R hR
      exact le_of_lt (lt_of_not_ge (show ¬ E (Z k R) ≤ ENNReal.ofReal M from hR))
    refine (measure_mono hsubset).trans ?_
    refine (meas_ge_le_lintegral_div (hE.comp (hZ k)).aemeasurable
      (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top).trans ?_
    apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top).2
    rw [← ENNReal.ofReal_mul hd.le, show d * M = max 1 C by
      rw [mul_comm, div_mul_cancel₀ _ hd.ne']]
    exact (hEZ k).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  let B := K ∩ {z : Window | ε ≤ ‖z‖}
  have hB : IsCompact B := hK.inter_right (isClosed_le continuous_const continuous_norm)
  let I := Mode × {r : ℝ // 0 < r}
  let U (i : I) := {z : Window | (i.2 : ℝ) < ‖z i.1‖}
  have hU (i : I) : IsOpen (U i) :=
    isOpen_lt continuous_const ((lp.evalCLM ℝ (fun _ : Mode => ℝ) 2 i.1).continuous.norm)
  have hcover : B ⊆ ⋃ i : I, U i := by
    intro z hz
    have hz0 : z ≠ 0 := fun he => by simpa [he, not_le_of_gt hε] using hz.2
    obtain ⟨i, hi⟩ : ∃ i : Mode, z i ≠ 0 := by
      by_contra! h
      apply hz0
      ext i
      exact h i
    obtain ⟨r, hr, hri⟩ := exists_between (norm_pos_iff.mpr hi)
    exact mem_iUnion.mpr ⟨(i, ⟨r, hr⟩), hri⟩
  obtain ⟨S, hS⟩ := hB.elim_finite_subcover U hU hcover
  have hsmall (i : I) :
      Tendsto (fun k => (ν : Measure Height) {R | (i.2 : ℝ) ≤ ‖a k i.1 R‖})
        atTop (𝓝 0) := by
    simpa only [sub_zero] using (tendstoInMeasure_iff_norm.mp (hcoord i.1)) i.2 i.2.2
  have hsum := tendsto_finsetSum S (fun i _ => hsmall i)
  simp only [Finset.sum_const_zero] at hsum
  filter_upwards [(tendsto_order.1 hsum).2 θ hθ] with k hk
  calc
    _ ≤ (ν : Measure Height) ((Z k) ⁻¹' Kᶜ ∪
        ⋃ i ∈ S, {R | (i.2 : ℝ) ≤ ‖a k i.1 R‖}) := by
      apply measure_mono
      intro R hR
      by_cases hmem : Z k R ∈ K
      · right
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hS (show Z k R ∈ B from ⟨hmem, hR⟩))
        obtain ⟨his, hiU⟩ := mem_iUnion.mp hi
        have hle : ‖Z k R i.1‖ ≤ ‖a k i.1 R‖ := by
          rw [ha, norm_mul, Real.norm_of_nonneg (hw i.1).le]
          exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one hs.le _)
        exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨his,
          (le_of_lt (show (i.2 : ℝ) < ‖Z k R i.1‖ from hiU)).trans hle⟩⟩
      · exact Or.inl hmem
    _ ≤ ENNReal.ofReal d + ∑ i ∈ S, (ν : Measure Height) {R | (i.2 : ℝ) ≤ ‖a k i.1 R‖} :=
      (measure_union_le _ _).trans (add_le_add (htail k) (measure_biUnion_finset_le S _))
    _ ≤ θ + θ := add_le_add hdθ.le hk.le
    _ < δ := (ENNReal.add_halves η).trans_lt hηδ

private theorem commonLift_pairing_eq_add (μφ : ProbabilityMeasure Height)
    (Q : ProbabilityMeasure (Height × Height))
    (hmean : ∀ x : ℤ × ℤ,
      (∫ h, (h x : ℝ) ∂((Q.map Prod.snd : ProbabilityMeasure Height) : Measure Height)) -
        ∫ h, (h x : ℝ) ∂(μφ : Measure Height) =
      ∫ h, (h 0 : ℝ) ∂((Q : Measure (Height × Height)).map hmsosTransferDisplacement))
    (hstat : HmsosStationaryErgodicDisplacement
      ((Q : Measure (Height × Height)).map hmsosTransferDisplacement))
    [IsProbabilityMeasure ((Q : Measure (Height × Height)).map hmsosTransferDisplacement)]
    (k : ℕ+) (p : Height × Height) {f : Plane → ℝ} (hf : HasCompactSupport f) :
    testPairing (Q.map Prod.snd : ProbabilityMeasure Height) k f p.2 =
      testPairing μφ k f p.1 +
        testPairing ((Q : Measure (Height × Height)).map hmsosTransferDisplacement) k f
          (hmsosTransferDisplacement p) := by
  let e : Plane ≃ₜ DiagonalPoint :=
    (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans Homeomorph.finTwoArrow
  let F := f ∘ e.symm
  have hFc : HasCompactSupport F := hf.comp_homeomorph e.symm
  have htest : coordinateChangeProductTest F = f := by
    funext u
    change f (e.symm (e u)) = f u
    rw [e.symm_apply_apply]
  obtain ⟨B, hB⟩ := hFc.isCompact.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hrad : ∀ u ∈ tsupport F, ‖u‖ ≤ (N : ℝ) := fun u hu => (hB u hu).trans hN.le
  rw [← htest, ← sub_eq_iff_eq_add']
  rw [hmsosCommonLift_pairing_diff μφ Q F hFc N hrad hmean,
    hmsosTestPairing_eq_finite_sum _ _ _ hFc N hrad]
  simp_rw [hmsosDisplacement_mean_const hstat]

private theorem tight_window_of_tendstoInDistribution {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (μ' : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (X : ℕ+ → Ω → Window) (Y : Ω' → Window)
    (h : TendstoInDistribution X atTop Y (fun _ => μ) μ') :
    IsTightMeasureSet (range fun k => μ.map (X k)) := by
  let P (k : ℕ+) : ProbabilityMeasure Window :=
    ⟨μ.map (X k), inferInstance⟩
  let P' : ProbabilityMeasure Window := ⟨μ'.map Y, inferInstance⟩
  have ht : Tendsto P atTop (𝓝 P') := h.tendsto
  have hk : Tendsto Nat.succPNat atTop atTop := by
    refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k.val, fun n hn => ?_⟩
    change k.val ≤ n + 1
    exact hn.trans (Nat.le_succ n)
  have hrange : range (P ∘ Nat.succPNat) = range P := by
    ext F
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨Nat.succPNat n, rfl⟩
    · rintro ⟨k, rfl⟩
      have he : Nat.succPNat (k.val - 1) = k := Subtype.ext (by
        change k.val - 1 + 1 = k.val
        have := k.pos
        omega)
      exact ⟨k.val - 1, congrArg P he⟩
  have hcompact := (ht.comp hk).isCompact_insert_range
  rw [hrange] at hcompact
  have hc : IsCompact (closure (range P)) :=
    hcompact.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) hcompact.isClosed)
  apply (isTightMeasureSet_of_isCompact_closure hc).subset
  rintro _ ⟨k, rfl⟩
  exact ⟨P k, mem_range_self k, rfl⟩

/-- Common-lift reconstruction, using the identification of local limits from tight window laws. -/
theorem hmsosCommonLiftLocalLimitOfFidi_of_windowTightness
    (hidentify : LocalGffLimitOfWindowTightnessStatement) :
    HmsosCommonLiftLocalLimitOfFidiStatement := by
  intro μφ σ B hφint href Q hfst hstat hsq hfidi
  let μ := Q.map Prod.snd
  let ν := Q.map hmsosTransferDisplacement
  let D := hmsosTransferDisplacement
  have hD : Measurable D := hmsosTransferDisplacement_measurable
  have hν : (ν : Measure Height) = (Q : Measure (Height × Height)).map D :=
    ProbabilityMeasure.toMeasure_map Q
  have hμ : (μ : Measure Height) = (Q : Measure (Height × Height)).map Prod.snd :=
    ProbabilityMeasure.toMeasure_map Q
  have hstatν : HmsosStationaryErgodicDisplacement (ν : Measure Height) := hν ▸ hstat
  have hsqν : Integrable (fun R : Height => (R 0 : ℝ) ^ 2) (ν : Measure Height) := by
    rw [hν]
    exact (integrable_map_measure (((hmsosDisplacementEval_measurable 0).pow_const 2).aestronglyMeasurable) hD.aemeasurable).mpr hsq
  let : IsProbabilityMeasure ((Q : Measure (Height × Height)).map hmsosTransferDisplacement) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  have hmean := hmsosCommonLift_mean_diff μφ hφint Q hfst hstat (hν ▸ hsqν)
  apply hidentify μ σ B _ hfidi
  intro ψ hψ hψc hψ1 hψpos χ hχ s hs
  obtain ⟨X, hXcoord, hX⟩ := exists_localFieldRealization μ hs hψ hψc hχ
  obtain ⟨Z, hZcoord, hZ⟩ := exists_localFieldRealization ν hs hψ hψc hχ
  obtain ⟨Y, γ, hYcoord, hYlim, _⟩ := href ψ hψ hψc hψ1 hψpos χ hχ s hs
  refine ⟨X, hXcoord, hX, fun j => ?_⟩
  let W (z : LocalField s χ) := z.val j
  have hW : Continuous W := (continuous_apply j).comp continuous_subtype_val
  let Zj (k : ℕ+) (R : Height) := W (Z k R)
  have hZj (k : ℕ+) : Measurable (Zj k) := hW.measurable.comp (hZ k)
  obtain ⟨_, ⟨C, hC⟩, hcoord⟩ :=
    hmsosDisplacementWindowEstimate ν hstatν hsqν ψ hψ hψc hψ1 hψpos χ hχ j
  have hZlim : TendstoInMeasure (ν : Measure Height) Zj atTop (fun _ => 0) := by
    refine displacementWindow_tendstoInMeasure ν hs Zj hZj _ (fun k i R => ?_) hcoord hC
    change (Z k R).coord j i = _
    rw [hZcoord, testPairing_pinnedMode_mul]
  have hZlimQ :
      TendstoInMeasure (Q : Measure (Height × Height)) (fun k p => Zj k (D p)) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm] at hZlim ⊢
    intro ε hε
    have hset (k : ℕ+) : MeasurableSet {R | ε ≤ ‖Zj k R - 0‖} :=
      measurableSet_le measurable_const ((hZj k).sub_const 0).norm
    have heq (k : ℕ+) :
        (Q : Measure (Height × Height)) {p | ε ≤ ‖Zj k (D p) - 0‖} =
          (ν : Measure Height) {R | ε ≤ ‖Zj k R - 0‖} := by
      rw [hν, Measure.map_apply hD (hset k)]
      rfl
    simpa only [heq] using hZlim ε hε
  let YQ (k : ℕ+) (p : Height × Height) := W (Y k p.1)
  let XQ (k : ℕ+) (p : Height × Height) := W (X k p.2)
  have hadd (k : ℕ+) (p : Height × Height) : XQ k p = YQ k p + Zj k (D p) := by
    ext i
    change (X k p.2).coord j i = (Y k p.1).coord j i + (Z k (D p)).coord j i
    rw [hXcoord, hYcoord, hZcoord, hν]
    exact commonLift_pairing_eq_add μφ Q hmean hstat k p (pinnedMode_test hψ hψc hψ1 hχ s j i).2.1
  have hYwindow : TendstoInDistribution (fun k => W ∘ Y k) atTop W
      (fun _ => (μφ : Measure Height)) (γ : Measure (LocalField s χ)) :=
    hYlim.continuous_comp hW
  have hYm (k : ℕ+) : AEMeasurable (W ∘ Y k)
      ((Q : Measure (Height × Height)).map Prod.fst) := by
    rw [hfst]
    exact hYwindow.forall_aemeasurable k
  have hYQ (k : ℕ+) : AEMeasurable (YQ k) (Q : Measure (Height × Height)) :=
    (hYm k).comp_aemeasurable measurable_fst.aemeasurable
  have hYQlim : TendstoInDistribution YQ atTop W (fun _ => (Q : Measure (Height × Height)))
      (γ : Measure (LocalField s χ)) := by
    refine ⟨hYQ, hW.measurable.aemeasurable, ?_⟩
    have hlaw (k : ℕ+) :
        (⟨(Q : Measure (Height × Height)).map (YQ k), inferInstance⟩ : ProbabilityMeasure Window) =
          ⟨(μφ : Measure Height).map (W ∘ Y k), inferInstance⟩ := by
      apply Subtype.ext
      change (Q : Measure (Height × Height)).map ((W ∘ Y k) ∘ Prod.fst) =
        (μφ : Measure Height).map (W ∘ Y k)
      rw [← AEMeasurable.map_map_of_aemeasurable (hYm k) measurable_fst.aemeasurable, hfst]
    simpa only [hlaw] using hYwindow.tendsto
  have hXQlim : TendstoInDistribution XQ atTop W (fun _ => (Q : Measure (Height × Height)))
      (γ : Measure (LocalField s χ)) := by
    apply tendstoInDistribution_of_tendstoInMeasure_sub XQ W hYQlim _ (fun k =>
      (hW.measurable.comp ((hX k).comp measurable_snd)).aemeasurable)
    convert hZlimQ using 1
    funext k p
    change XQ k p - YQ k p = _
    rw [hadd, add_sub_cancel_left]
  have hmaps (k : ℕ+) :
      (μ : Measure Height).map (W ∘ X k) = (Q : Measure (Height × Height)).map (XQ k) := by
    rw [hμ, Measure.map_map (hW.measurable.comp (hX k)) measurable_snd]
    rfl
  change IsTightMeasureSet (range fun k => (μ : Measure Height).map (W ∘ X k))
  simpa only [hmaps] using tight_window_of_tendstoInDistribution _ _ XQ W hXQlim

/-- The common-lift physical height has the local GFF limit of the reference height
when its finite-test limit is known. -/
theorem hmsosCommonLiftLocalLimitOfFidi : HmsosCommonLiftLocalLimitOfFidiStatement :=
  hmsosCommonLiftLocalLimitOfFidi_of_windowTightness localGffLimitOfWindowTightness

end

end TiltedIsing.Impl.Transfer

end
