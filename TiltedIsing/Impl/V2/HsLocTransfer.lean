-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.HsLocReduction
import TiltedIsing.Impl.V2.HsLocTransferRegular
import TiltedIsing.Impl.V2.LocalFieldCoordinates
import TiltedIsing.Impl.V2.LocalFieldPolish
import TiltedIsing.Impl.V2.PinnedModeFidi
import all TiltedIsing.Impl.Transfer.HmsosLeafSpectralTightness
import all TiltedIsing.Impl.Transfer.HmsosCoefficientRgCovariance
import all TiltedIsing.Impl.V2.LocalFieldFourier
import all TiltedIsing.Impl.V2.AffineTightness
import TiltedIsing.Impl.V2.AffinePairing
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ContDiff Topology

namespace TiltedIsing.V2

open TiltedIsing.Impl.Height TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Height" => (ℤ × ℤ → ℤ)
local notation "Mode" => (ℤ × ℤ) × Bool

private theorem exists_windowCutoff : ∃ χ : ℕ → Plane → ℝ, IsWindowCutoff χ := by
  have hχ (j : ℕ) :
      ∃ f : Plane → ℝ, ContDiff ℝ ∞ f ∧
        (∀ u, (∀ i, |u i| ≤ (j : ℝ) + 1) → f u = 1) ∧
        tsupport f ⊆ {u | ∀ i, |u i| < 2 * ((j : ℝ) + 2)} := by
    let inner : Set Plane := ⋂ i : Fin 2, {u | |u i| ≤ (j : ℝ) + 1}
    let middle : Set Plane := ⋂ i : Fin 2, {u | |u i| < (j : ℝ) + 2}
    let closedMiddle : Set Plane := ⋂ i : Fin 2, {u | |u i| ≤ (j : ℝ) + 2}
    have hc (i : Fin 2) : Continuous (fun u : Plane => |u i|) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).abs
    have hi : IsClosed inner := isClosed_iInter fun i => isClosed_le (hc i) continuous_const
    have hm : IsOpen middle := isOpen_iInter_of_finite fun i => isOpen_lt (hc i) continuous_const
    have hcm : IsClosed closedMiddle :=
      isClosed_iInter fun i => isClosed_le (hc i) continuous_const
    have him : inner ⊆ middle := by
      intro u hu
      refine mem_iInter.mpr fun i => ?_
      have h : |u i| ≤ (j : ℝ) + 1 := mem_iInter.mp hu i
      change |u i| < (j : ℝ) + 2
      linarith
    obtain ⟨f, hf, _, hsupport, hone⟩ := exists_contDiff_support_eq_eq_one_iff hm hi him
    refine ⟨f, hf, fun u hu => (hone u).mp (mem_iInter.mpr hu), ?_⟩
    have hclose : tsupport f ⊆ closedMiddle := by
      change closure (support f) ⊆ closedMiddle
      rw [hsupport]
      refine closure_minimal (fun u hu => mem_iInter.mpr fun i => ?_) hcm
      have h : |u i| < (j : ℝ) + 2 := mem_iInter.mp hu i
      exact h.le
    intro u hu i
    have h : |u i| ≤ (j : ℝ) + 2 := mem_iInter.mp (hclose hu) i
    linarith [Nat.cast_nonneg (α := ℝ) j]
  choose χ hχ using hχ
  exact ⟨χ, hχ⟩

private theorem exists_cell_hsLoc {s : ℝ} (hs : 0 < s) (μ : ProbabilityMeasure Height)
    (k : ℕ+) (h : Height) :
    ∃ v : HsLoc s, ∀ φ : PlaneTest, v.1 φ = testPairing (μ : Measure Height) k φ h := by
  obtain ⟨v, hv⟩ := exists_hsLoc_of_measurable_boundedOnCompacts s hs (cellHeight μ k h)
    (measurable_cellHeight μ k h) (fun K hK => by
      obtain ⟨C, _, hC⟩ := cellHeight_bounded_on_compact μ k h K hK
      exact ⟨C, hC⟩)
  refine ⟨v, fun φ => (hv φ).2.trans ?_⟩
  exact integral_cellHeight_test μ k h φ
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport) φ.hasCompactSupport

private theorem exists_affine_hsLoc {s : ℝ} (hs : 0 < s) (ν : StationaryErgodicLozengeLaw)
    (k : ℕ+) (M : PlaneHoneycombMatching) :
    ∃ v : HsLoc s, ∀ φ : PlaneTest, v.1 φ = affinePairingV2_1 ν k φ M := by
  have hc := affineHeight_continuous ν k M
  obtain ⟨v, hv⟩ := exists_hsLoc_of_measurable_boundedOnCompacts s hs (affineHeight ν k M)
    hc.measurable (continuous_boundedOnCompacts hc)
  exact ⟨v, fun φ => (hv φ).2.trans (affinePairingV2_1_eq_integral ν k φ M).symm⟩

private theorem exists_pinned_hsLoc_realizations {Ω : Type} {s : ℝ}
    (hS : HsLocTheorem s) (ψ : PlaneTest) (hψ : ∫ x, ψ x = 1)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    (X : ℕ+ → (Plane → ℝ) → Ω → ℝ)
    (hX : ∀ k z, ∃ u : HsLoc s, ∀ φ : PlaneTest, u.1 φ = X k φ z) :
    ∃ e : HsLoc s ≃ₜ LocalField s χ,
      ∀ k z, ∃ v : HsLoc s,
        (∀ φ : PlaneTest, v.1 φ = X k φ z - X k ψ z * ∫ x, φ x) ∧
        ∀ (j : ℕ) (i : Mode), (e v).coord j i = X k (pinnedMode s ψ χ j i) z := by
  obtain ⟨_, _, pin, hpin, _, hchart⟩ := hS
  obtain ⟨e, _, he⟩ := hchart χ hχ
  refine ⟨e, fun k z => ?_⟩
  obtain ⟨u, hu⟩ := hX k z
  refine ⟨pin ψ u, fun φ => ?_, fun j i => ?_⟩
  · rw [(hpin ψ hψ).2, hu, hu]
  · obtain ⟨hd, hc, _⟩ := pinnedMode_test ψ.contDiff ψ.hasCompactSupport hψ hχ s j i
    let φ : PlaneTest := ⟨pinnedMode s ψ χ j i, hd, hc, subset_univ _⟩
    exact (he ψ hψ u j i φ (fun _ => rfl)).trans (hu φ)

private theorem pinTest_is_test (ψ φ : PlaneTest) (hψ : ∫ x, ψ x = 1) :
    ContDiff ℝ ∞ (pinTest ψ φ) ∧ HasCompactSupport (pinTest ψ φ) ∧
      ∫ x, pinTest ψ φ x = 0 := by
  let c := ∫ x, φ x
  change ContDiff ℝ ∞ (fun x => φ x - c * ψ x) ∧
    HasCompactSupport (fun x => φ x - c * ψ x) ∧ (∫ x, φ x - c * ψ x) = 0
  have hφi : Integrable (φ : Plane → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hψi : Integrable (ψ : Plane → ℝ) := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  refine ⟨φ.contDiff.sub (contDiff_const.mul ψ.contDiff),
    φ.hasCompactSupport.sub (ψ.hasCompactSupport.mul_left (f := fun _ => c)), ?_⟩
  rw [integral_sub hφi (hψi.const_mul c), integral_const_mul, hψ, mul_one, sub_self]

private theorem testPairing_pinTest (μ : Measure Height) (k : ℕ+) (h : Height)
    (ψ φ : PlaneTest) :
    testPairing μ k (pinTest ψ φ) h =
      testPairing μ k φ h - testPairing μ k ψ h * ∫ x, φ x := by
  rw [mul_comm (testPairing μ k ψ h)]
  exact testPairing_sub_const μ k h φ ψ _ φ.hasCompactSupport ψ.hasCompactSupport
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)

private theorem stdLocalTightness_of_realization {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ+ → (Plane → ℝ) → Ω → ℝ}
    (hS : SobolevPackageV2_2) (hX : LocalTightnessV2_1 P X)
    (hr : ∀ s, 0 < s → ∀ k z, ∃ u : HsLoc s, ∀ φ : PlaneTest, u.1 φ = X k φ z) :
    StdLocalTightness P X := by
  intro ψ hψ hψ₀ s hs
  obtain ⟨χ, hχ⟩ := exists_windowCutoff
  obtain ⟨e, he⟩ := exists_pinned_hsLoc_realizations (hS s hs) ψ hψ hχ X (hr s hs)
  obtain ⟨Y, hYm, hY, hYt⟩ :=
    hX ψ ψ.contDiff ψ.hasCompactSupport hψ hψ₀ χ hχ s hs
  let H (k : ℕ+) : Ω → HsLoc s := e.symm ∘ Y k
  refine ⟨H, fun k => e.symm.continuous.measurable.comp_aemeasurable (hYm k), ?_, ?_⟩
  · intro k
    have hcoords : ∀ j : ℕ, ∀ i : Mode,
        ∀ᵐ z ∂P, (Y k z).coord j i = X k (pinnedMode s ψ χ j i) z := hY k
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hcoords j)] with z hz
    obtain ⟨v, hv, hvc⟩ := he k z
    have hvY : e v = Y k z := LocalField.measurableEmbedding_coords.injective
      (funext fun ji => (hvc ji.1 ji.2).trans (hz ji.1 ji.2).symm)
    simpa only [H, comp_apply, ← hvY, Homeomorph.symm_apply_apply] using hv
  · let : T2Space (HsLoc s) := e.symm.t2Space
    apply (hYt.map e.symm.continuous).subset
    rintro _ ⟨k, rfl⟩
    refine ⟨P.map (Y k), mem_range_self k, ?_⟩
    exact AEMeasurable.map_map_of_aemeasurable e.symm.continuous.measurable.aemeasurable (hYm k)

public section

/-- Transfer the pinned GFF limit to the standard local Sobolev topology. -/
theorem gffTransferPackageV2_2 : GffTransferPackageV2_2 := by
  intro hS μ σ L hG hX ψ hψ hψ₀ s hs
  obtain ⟨χ, hχ⟩ := exists_windowCutoff
  obtain ⟨e, he⟩ := exists_pinned_hsLoc_realizations (hS s hs) ψ hψ hχ
    (testPairing (μ : Measure Height)) (exists_cell_hsLoc hs μ)
  obtain ⟨X, γ₀, hXc, hXl, _⟩ := hX ψ ψ.contDiff ψ.hasCompactSupport hψ hψ₀ χ hχ s hs
  let H (k : ℕ+) : Height → HsLoc s := e.symm ∘ X k
  let γ := γ₀.map e.symm
  have hH k h φ : (H k h).1 φ = testPairing (μ : Measure Height) k φ h -
      testPairing (μ : Measure Height) k ψ h * ∫ x, φ x := by
    obtain ⟨v, hv, hvc⟩ := he k h
    have hvX : e v = X k h := LocalField.measurableEmbedding_coords.injective
      (funext fun ji => (hvc ji.1 ji.2).trans (hXc k h ji.1 ji.2).symm)
    simpa only [H, comp_apply, ← hvX, Homeomorph.symm_apply_apply] using hv φ
  have hconv : TendstoInDistribution H atTop id (fun _ => (μ : Measure Height))
      (γ : Measure (HsLoc s)) := by
    have hc := hXl.continuous_comp e.symm.continuous
    refine ⟨hc.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
    simpa only [γ, ProbabilityMeasure.toMeasure_map, Measure.map_id, comp_id] using hc.tendsto
  refine ⟨H, γ, hH, hconv, fun m f => ?_⟩
  let F (u : HsLoc s) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun a => u.1 (f a))
  have hF : Continuous F :=
    (PiLp.continuous_toLp 2 (fun _ => ℝ)).comp (continuous_pi fun a => (hS s hs).2.1 (f a))
  obtain ⟨hPSD, hlim⟩ := hG m (fun a => pinTest ψ (f a)) (fun a => pinTest_is_test ψ (f a) hψ)
  refine ⟨hPSD, ?_⟩
  have heq : (fun k => F ∘ H k) = (fun k h => (WithLp.toLp 2 (fun a =>
      testPairing (μ : Measure Height) k (pinTest ψ (f a)) h) : EuclideanSpace ℝ (Fin m))) := by
    funext k h
    simp only [F, comp_apply, hH, testPairing_pinTest]
  have hFlim := hconv.continuous_comp hF
  rw [heq] at hFlim
  simpa only [comp_id, Measure.map_id] using tendstoInDistribution_unique _ hFlim hlim

/-- Transfer tightness of the pinned cell fields to the standard local Sobolev topology. -/
theorem cellTightnessPackageV2_2 : CellTightnessPackageV2_2 := by
  intro hS μ hX
  exact stdLocalTightness_of_realization hS hX (fun _ hs => exists_cell_hsLoc hs μ)

/-- Transfer tightness of the pinned affine interpolations to the standard local Sobolev topology. -/
theorem affineTightnessTransferPackageV2_2 : AffineTightnessTransferPackageV2_2 := by
  intro hS ν hX
  exact stdLocalTightness_of_realization hS hX (fun _ hs => exists_affine_hsLoc hs ν)

end

end TiltedIsing.V2
