-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosTheoremConditional
public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitLaw

/-! # Physical self-rooting preserves the local Sobolev limit -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

local notation "Height" => HexCoord → ℤ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def rootHeight (h : Height) : Height :=
  fun x => h x - h 0

private theorem measurable_rootHeight : Measurable rootHeight := by
  unfold rootHeight
  fun_prop

private def planeToProduct : Plane ≃L[ℝ] (ℝ × ℝ) :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
    (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv

private def sineTestDomain (U : CorrectionRectangle) : Set Plane :=
  planeToProduct ⁻¹' (Set.Icc U.lower.1 U.upper.1 ×ˢ Set.Icc U.lower.2 U.upper.2)

private theorem sineTestDomain_compact (U : CorrectionRectangle) :
    IsCompact (sineTestDomain U) :=
  (planeToProduct.toHomeomorph.isCompact_preimage).2 (isCompact_Icc.prod isCompact_Icc)

private theorem sineTest_support (U : CorrectionRectangle) (j : ℕ × ℕ) :
    Function.support (hmsosRectangleSineTest U j) ⊆ sineTestDomain U := by
  intro u hu
  have hm : (u 0, u 1) ∈ U.window := by
    by_contra hn
    exact hu (Set.indicator_of_notMem hn _)
  exact ⟨⟨hm.1.1.le, hm.1.2⟩, ⟨hm.2.1.le, hm.2.2⟩⟩

/-- The extended sine mode is integrable on the plane. -/
theorem hmsosRectangleSineTest_integrable (U : CorrectionRectangle) (j : ℕ × ℕ) :
    Integrable (hmsosRectangleSineTest U j) volume := by
  let S := planeToProduct ⁻¹' U.window
  have hS : MeasurableSet S := U.measurableSet_window.preimage planeToProduct.continuous.measurable
  have hSK : S ⊆ sineTestDomain U := fun _ h =>
    ⟨⟨h.1.1.le, h.1.2⟩, ⟨h.2.1.le, h.2.2⟩⟩
  have hf : IntegrableOn (U.sineMode j ∘ planeToProduct) (sineTestDomain U) volume :=
    ((U.continuous_sineMode j).comp planeToProduct.continuous).continuousOn.integrableOn_compact
      (sineTestDomain_compact U)
  exact (hf.mono_set hSK).integrable_indicator hS

/-- The extended sine mode is supported in its closed rectangle. -/
theorem hmsosRectangleSineTest_hasCompactSupport (U : CorrectionRectangle) (j : ℕ × ℕ) :
    HasCompactSupport (hmsosRectangleSineTest U j) :=
  (sineTestDomain_compact U).of_isClosed_subset isClosed_closure
    (closure_minimal (sineTest_support U j) (sineTestDomain_compact U).isClosed)

private theorem testPairing_addConstant
    (μ ν : Measure Height) (k : ℕ+) (h g : Height)
    (c : ℝ)
    (he : ∀ x, (g x : ℝ) - (∫ q, (q x : ℝ) ∂ν) =
      (h x : ℝ) - (∫ q, (q x : ℝ) ∂μ) + c)
    (f : Plane → ℝ) (hf : Integrable f volume) (hfc : HasCompactSupport f) :
    TiltedIsing.testPairing ν k f g = TiltedIsing.testPairing μ k f h + c * ∫ u, f u := by
  obtain ⟨F, hzero, hsum⟩ := hmsosTestCell_weights k f hf hfc
  change (∑' x, ((g x : ℝ) - ∫ q, (q x : ℝ) ∂ν) * ∫ u in hmsosTestCell k x, f u) =
    (∑' x, ((h x : ℝ) - ∫ q, (q x : ℝ) ∂μ) * ∫ u in hmsosTestCell k x, f u) + _
  simp_rw [he, add_mul]
  rw [tsum_eq_sum (s := F), tsum_eq_sum (s := F), Finset.sum_add_distrib,
    ← Finset.mul_sum, hsum]
  all_goals intro x hx; simp [hzero x hx]

private theorem normalizedField_eq_of_addConstant
    {μ ν : Measure Height} {k : ℕ+} {h g : Height}
    {s : ℝ} {η : HmsosUnitTest} {a b : HmsosLocalSobolevField s η}
    (ha : HmsosRealizesTestPairing μ k h a) (hb : HmsosRealizesTestPairing ν k g b)
    (c : ℝ)
    (he : ∀ x, (g x : ℝ) - (∫ q, (q x : ℝ) ∂ν) =
      (h x : ℝ) - (∫ q, (q x : ℝ) ∂μ) + c) : a = b := by
  have hp (f : Plane → ℝ) (hf : Integrable f volume) (hfc : HasCompactSupport f) :
      TiltedIsing.testPairing ν k f g - (∫ u, f u) * TiltedIsing.testPairing ν k η.1.1 g =
      TiltedIsing.testPairing μ k f h - (∫ u, f u) * TiltedIsing.testPairing μ k η.1.1 h := by
    rw [testPairing_addConstant μ ν k h g c he f hf hfc,
      testPairing_addConstant μ ν k h g c he η.1.1
        (η.1.2.1.continuous.integrable_of_hasCompactSupport η.1.2.2) η.1.2.2, η.2]
    ring
  have hpair : a.pairing = b.pairing := by
    funext f
    rw [ha.1 f, hb.1 f, hp f.1 (f.2.1.continuous.integrable_of_hasCompactSupport f.2.2) f.2.2]
  have hrect : a.rectangle = b.rectangle := by
    funext U
    apply Subtype.ext
    funext j
    have hh := (ha.2 U j).trans ((hp _ (hmsosRectangleSineTest_integrable U j)
      (hmsosRectangleSineTest_hasCompactSupport U j)).symm.trans (hb.2 U j).symm)
    exact (div_left_inj' (hmsosSobolevWeight_pos U s j).ne').mp hh
  cases a
  cases b
  simp_all

private theorem centeredMean_rootHeight (μ : ProbabilityMeasure Height)
    (hint : ∀ x, Integrable (fun h : Height => (h x : ℝ)) (μ : Measure Height))
    (x : HexCoord) :
    (∫ h, (h x : ℝ) ∂(μ.map rootHeight : Measure Height)) =
      (∫ h, (h x : ℝ) ∂(μ : Measure Height)) - ∫ h, (h 0 : ℝ) ∂(μ : Measure Height) := by
  have hm : Measurable (fun h : Height => (h x : ℝ)) := by fun_prop
  rw [ProbabilityMeasure.toMeasure_map, integral_map measurable_rootHeight.aemeasurable
    hm.aestronglyMeasurable]
  simp only [rootHeight, Int.cast_sub, integral_sub (hint x) (hint 0)]

private theorem testPairing_finite_eq {μ : Measure Height} {k : ℕ+}
    {F : Finset HexCoord} {f : Plane → ℝ}
    (hf : ∀ x ∉ F, ∫ u in hmsosTestCell k x, f u = 0)
    {h g : Height} (he : F.restrict h = F.restrict g) :
    TiltedIsing.testPairing μ k f h = TiltedIsing.testPairing μ k f g := by
  change (∑' x, ((h x : ℝ) - ∫ q, (q x : ℝ) ∂μ) * ∫ u in hmsosTestCell k x, f u) =
    (∑' x, ((g x : ℝ) - ∫ q, (q x : ℝ) ∂μ) * ∫ u in hmsosTestCell k x, f u)
  rw [tsum_eq_sum (s := F), tsum_eq_sum (s := F)]
  · apply Finset.sum_congr rfl
    intro x hx
    have hpoint : h x = g x := congrFun he ⟨x,hx⟩
    simp only [hpoint]
  all_goals intro x hx; rw [hf x hx, mul_zero]

private theorem continuous_finiteHeight_factor {α : Type*} [TopologicalSpace α]
    (F : Finset HexCoord) (g : Height → α)
    (h : ∀ a b, F.restrict a = F.restrict b → g a = g b) : Continuous g := by
  classical
  let extend (w : F → ℤ) (x : HexCoord) := if hx : x ∈ F then w ⟨x,hx⟩ else 0
  have he : g = (g ∘ extend) ∘ F.restrict := by
    funext x
    apply h
    funext y
    simp [extend, Finset.restrict, y.property]
  rw [he]
  exact (continuous_of_discreteTopology : Continuous (g ∘ extend)).comp (continuous_pi fun _ =>
    continuous_apply _)

/-- A realization of the centered cellwise tests is continuous in the local
Sobolev field topology. On each bounded rectangle only finitely many heights
can affect its entire spectral field. -/
theorem hmsosRealizesTestPairing_continuous {μ : Measure Height} {k : ℕ+}
    {s : ℝ} {η : HmsosUnitTest} (X : Height → HmsosLocalSobolevField s η)
    (hX : ∀ h, HmsosRealizesTestPairing μ k h (X h)) : Continuous X := by
  apply continuous_induced_rng.mpr
  obtain ⟨F, hF⟩ := hmsosTestCell_support k (tsupport η.1.1) η.1.2.2.isCompact
  have hη := hF η.1.1 subset_closure
  have hunion (G : Finset HexCoord) (a b : Height)
      (he : (F ∪ G).restrict a = (F ∪ G).restrict b) :
      F.restrict a = F.restrict b ∧ G.restrict a = G.restrict b := by
    refine ⟨?_, ?_⟩
    · funext x
      exact congrFun he ⟨x, Finset.mem_union_left G x.property⟩
    · funext x
      exact congrFun he ⟨x, Finset.mem_union_right F x.property⟩
  apply Continuous.prodMk
  · apply continuous_pi
    intro f
    obtain ⟨G, hG⟩ := hmsosTestCell_support k (tsupport f.1) f.2.2.isCompact
    apply continuous_finiteHeight_factor (F ∪ G)
    intro a b he
    obtain ⟨ha, hb⟩ := hunion G a b he
    rw [(hX a).1 f, (hX b).1 f, testPairing_finite_eq (hG f.1 subset_closure) hb,
      testPairing_finite_eq hη ha]
  · apply continuous_pi
    intro U
    obtain ⟨G, hG⟩ := hmsosTestCell_support k (sineTestDomain U) (sineTestDomain_compact U)
    apply continuous_finiteHeight_factor (F ∪ G)
    intro a b he
    obtain ⟨ha, hb⟩ := hunion G a b he
    apply Subtype.ext
    funext j
    have hj := testPairing_finite_eq (μ := μ) (hG _ (sineTest_support U j)) hb
    have hh := (hX a).2 U j
    rw [hj, testPairing_finite_eq hη ha, ← (hX b).2 U j] at hh
    exact (div_left_inj' (hmsosSobolevWeight_pos U s j).ne').mp hh

private theorem hasGffScalingLimit_rootHeight (μ : ProbabilityMeasure Height)
    (hint : ∀ x, Integrable (fun h : Height => (h x : ℝ)) (μ : Measure Height))
    (σ : ℝ) (L : Plane ≃ₗ[ℝ] Plane) (hg : TiltedIsing.HasGFFScalingLimit μ σ L) :
    TiltedIsing.HasGFFScalingLimit (μ.map rootHeight) σ L := by
  let diag (h : Height) : Height × Height := (h,h)
  have hd : Measurable diag := measurable_id.prodMk measurable_id
  have hs : (μ.map diag).map Prod.snd = μ := by
    apply Subtype.ext
    simp [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd hd, diag,
      Function.comp_def, Measure.map_id']
  have hr : (μ.map diag).map hmsosPhysicalRootedHeight = μ.map rootHeight := by
    apply Subtype.ext
    change ((μ.map diag).map hmsosPhysicalRootedHeight : Measure Height) =
      (μ.map rootHeight : Measure Height)
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hmsosPhysicalRootedHeight_continuous.measurable hd]
    rfl
  have hI (x : HexCoord) : Integrable (fun p : Height × Height => (p.2 x : ℝ))
      (μ.map diag : Measure _) := by
    rw [ProbabilityMeasure.toMeasure_map]
    have hm : Measurable (fun p : Height × Height => (p.2 x : ℝ)) := by fun_prop
    exact (integrable_map_measure hm.aestronglyMeasurable hd.aemeasurable).2 (hint x)
  rw [← hr]
  exact hmsosHasGFFScalingLimit_selfRoot (μ.map diag) hI σ L (hs.symm ▸ hg)

/-- Changing the common root to the sample's own physical height at zero
preserves the complete normalized field and its local Sobolev limit.
Both the smooth-test and rectangle spectral observations are preserved. -/
theorem hmsosHasLocalSobolevGffLimit_selfRoot
    (μ : ProbabilityMeasure Height)
    (hint : ∀ x, Integrable (fun h : Height => (h x : ℝ)) (μ : Measure Height))
    (σ : ℝ) (L : Plane ≃ₗ[ℝ] Plane) (s₀ : ℝ)
    (hg : HmsosHasLocalSobolevGffLimit μ σ L s₀) :
    HmsosHasLocalSobolevGffLimit (μ.map (fun h x => h x - h 0)) σ L s₀ := by
  let ν := μ.map rootHeight
  change HmsosHasLocalSobolevGffLimit ν σ L s₀
  refine ⟨hasGffScalingLimit_rootHeight μ hint σ L hg.1, ?_⟩
  intro s hs η
  obtain ⟨X, Q, hX, hQ, ht⟩ := hg.2 s hs η
  have hmean (x : HexCoord) := centeredMean_rootHeight μ hint x
  let c : ℝ := ∫ h, (h 0 : ℝ) ∂(μ : Measure Height)
  have hpair (k : ℕ+) (h : Height) (f : Plane → ℝ)
      (hf : Integrable f volume) (hfc : HasCompactSupport f) :
      TiltedIsing.testPairing ν k f h = TiltedIsing.testPairing μ k f h + c * ∫ u, f u :=
    testPairing_addConstant _ _ k h h c (fun x => by rw [hmean]; dsimp [c]; ring) f hf hfc
  have hnormalized (k : ℕ+) (h : Height) :
      HmsosRealizesTestPairing (ν : Measure Height) k h (X k h) := by
    have hEq (f : Plane → ℝ) (hf : Integrable f volume) (hfc : HasCompactSupport f) :
        TiltedIsing.testPairing μ k f h - (∫ u, f u) * TiltedIsing.testPairing μ k η.1.1 h =
        TiltedIsing.testPairing ν k f h - (∫ u, f u) * TiltedIsing.testPairing ν k η.1.1 h := by
      rw [hpair k h f hf hfc, hpair k h η.1.1
        (η.1.2.1.continuous.integrable_of_hasCompactSupport η.1.2.2) η.1.2.2, η.2]
      ring
    exact ⟨fun f => (hX k h).1 f |>.trans (hEq f.1
      (f.2.1.continuous.integrable_of_hasCompactSupport f.2.2) f.2.2),
      fun U j => (hX k h).2 U j |>.trans (hEq _ (hmsosRectangleSineTest_integrable U j)
        (hmsosRectangleSineTest_hasCompactSupport U j))⟩
  have he (k : ℕ+) (h : Height) : X k h = X k (rootHeight h) := by
    apply normalizedField_eq_of_addConstant (hX k h) (hnormalized k (rootHeight h)) (c - h 0)
    intro x
    rw [hmean]
    simp only [rootHeight, Int.cast_sub]
    dsimp [c]
    ring
  have hm (k : ℕ+) : Measurable (X k) := (hmsosRealizesTestPairing_continuous (X k) (hX k)).measurable
  refine ⟨X, Q, hnormalized, hQ, ⟨fun k => (hm k).aemeasurable, ht.aemeasurable_limit, ?_⟩⟩
  apply ht.tendsto.congr
  intro k
  apply Subtype.ext
  change (μ : Measure Height).map (X k) = (ν : Measure Height).map (X k)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (hm k) measurable_rootHeight]
  exact congrArg ((μ : Measure Height).map) (funext (he k))

/-- Apply the common-root transfer to the physical final field and pass
to the actual SOS self-rooted law, including local Sobolev convergence. -/
theorem sosPhysicalSelfRoot_gff_of_commonRoot
    (μ : ProbabilityMeasure SosPhysicalTriple)
    (hint : ∀ x, Integrable (fun h : Height => (h x : ℝ))
      (μ.map (fun p => p 0) : Measure Height))
    (σ : ℝ) (L : Plane ≃ₗ[ℝ] Plane)
    (hg : HmsosHasLocalSobolevGffLimit (μ.map (fun p => p 0)) σ L 2) :
    HmsosHasLocalSobolevGffLimit (μ.map sosPhysicalSelfRoot) σ L 2 := by
  have he : (μ.map (fun p => p 0)).map rootHeight = μ.map sosPhysicalSelfRoot := by
    apply Subtype.ext
    change ((μ.map (fun p => p 0)).map rootHeight : Measure Height) =
      (μ.map sosPhysicalSelfRoot : Measure Height)
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_rootHeight (measurable_pi_apply 0)]
    rfl
  rw [← he]
  exact hmsosHasLocalSobolevGffLimit_selfRoot _ hint σ L 2 hg

/-- Apply the common-root transfer to the physical final field and pass
to the actual SOS self-rooted law for finite families of smooth tests. -/
theorem sosPhysicalSelfRoot_fidiGff_of_commonRoot
    (μ : ProbabilityMeasure SosPhysicalTriple)
    (hint : ∀ x, Integrable (fun h : Height => (h x : ℝ))
      (μ.map (fun p => p 0) : Measure Height))
    (σ : ℝ) (L : Plane ≃ₗ[ℝ] Plane)
    (hg : TiltedIsing.HasGFFScalingLimit (μ.map (fun p => p 0)) σ L) :
    TiltedIsing.HasGFFScalingLimit (μ.map sosPhysicalSelfRoot) σ L := by
  have he : (μ.map (fun p => p 0)).map rootHeight = μ.map sosPhysicalSelfRoot := by
    apply Subtype.ext
    change ((μ.map (fun p => p 0)).map rootHeight : Measure Height) =
      (μ.map sosPhysicalSelfRoot : Measure Height)
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_rootHeight (measurable_pi_apply 0)]
    rfl
  rw [← he]
  exact hasGffScalingLimit_rootHeight _ hint σ L hg

end
end TiltedIsing.Impl.Transfer
end
