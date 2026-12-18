-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeAnchor
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFastEntry
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchorTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeOccurrences
import Mathlib.Tactic

/-! # Retained slots in the same cell sampling carrier as fast slots -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem chargeCellSite_eq (α : Fin 4) (x : Position) :
    preparedParentChargeCellSite α x =
      ⟨(((x - chartCellSite α 0).1 : ℝ) + (x - chartCellSite α 0).2) / 2,
       (((x - chartCellSite α 0).1 : ℝ) - (x - chartCellSite α 0).2) / 2⟩ := by
  rcases x with ⟨a, b⟩
  unfold preparedParentChargeCellSite chartChargeCoordinate
  fin_cases α <;> norm_num [chartCellSite, chartCellDisplacement, chartCellMomentum]

private theorem restoredCellFieldTest_translate (D : InfraredShellData) {j n : ℕ}
    (q : Probe j n) (t : Position) (i : Fin n) (F : PlaneField) :
    preparedParentRestoredCellFieldTest D q t i F =
      preparedParentRestoredCellFieldTest D q 0 i (printedFieldTranslate t F) := by
  have he : preparedParentRestoredCellFieldTest D q t i =
      (preparedParentRestoredCellFieldTest D q 0 i).comp (printedFieldTranslate t) := by
    refine Finsupp.basisSingleOne.ext fun v => ?_
    change preparedParentRestoredCellFieldTest D q t i (planeFieldAt v) =
      preparedParentRestoredCellFieldTest D q 0 i (printedFieldTranslate t (planeFieldAt v))
    rw [printedFieldTranslate_at, map_smul]
    simp only [preparedParentRestoredCellFieldTest, planeFieldAt,
      Finsupp.linearCombination_single, add_zero, smul_eq_mul]
    have h₀ : fermiPhase v.2 0 = 1 := by simp [fermiPhase, positionCharacter]
    simp only [h₀, one_mul]
  exact DFunLike.congr_fun he F

private theorem restoredCellFieldTest_charge (D : InfraredShellData) {j n : ℕ}
    (q : Probe j n) (i : Fin n) (α : Fin 4) (x : Position) :
    preparedParentRestoredCellFieldTest D q 0 i (preparedParentPhysicalCharge α x) =
      (if α = q.color i then 1 else 0) *
        (preparedParentCellPacket D (q.packet i) (q.color i)).value
          (preparedParentChargeCellSite (q.color i) x) := by
  classical
  have hm : (∑ γ : Fin 4, chartMajoranaEntry α γ * chartMajoranaInverseEntry γ (q.color i)) =
      if α = q.color i then 1 else 0 := by
    have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M α (q.color i))
      chartMajoranaInverseEntry_mul.1
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] using hh
  have h₀ (γ : Fin 4) : fermiPhase γ 0 = 1 := by simp [fermiPhase, positionCharacter]
  simp only [preparedParentPhysicalCharge, map_sum, map_smul, smul_eq_mul,
    preparedParentRestoredCellFieldTest, planeFieldAt, Finsupp.linearCombination_single,
    add_zero, h₀, one_mul, chargeCellSite_eq]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, hm]

/-- A retained occurrence uses the contraction sampler whenever the packet
radius fits in its plateau. This includes packets on the incoming
positive shell itself. -/
theorem preparedParentRetainedCharge_hasSum_of_radius_le (D : InfraredShellData) (j : ℕ) {l n : ℕ}
    (hR : chartCellSamplingRadius D l ≤ chartCellSamplingRadius D j) (q : Probe l n) (i : Fin n) (α : Fin 4) (x : Position)
    (s : Fin 2) (u : Position) :
    let t := preparedParentCellAnchorEquiv (s, u)
    let d := chartCellSamplingRadius D j
    let φ := preparedParentCellPacket D (q.packet i) (q.color i)
    let y := preparedParentChargeCellSite (q.color i) (x + t)
    let c := fermiPhase (chartFirstMajorana (infraredLabelFlavor α)) t *
      (if preparedParentAnchorCharge s α = q.color i then 1 else 0)
    HasSum (fun a : Fin 2 → ℤ => c * preparedParentCellSample d y a *
      φ.value (⟨(a 0 : ℝ), (a 1 : ℝ)⟩ : ℂ))
      (preparedParentRestoredCellFieldTest D q t i (preparedParentPhysicalCharge α x)) := by
  intro t d φ y c
  have hd : 0 < d := chartCellSamplingRadius_pos D j
  have hπ : 2 * d < Real.pi := by
    dsimp only [d]
    linarith [chartCellSamplingRadius_lt D j]
  have hs := (φ.jet_sampling_circularRadius hd hR hπ JetMultiIndex.zero y).mul_left c
  rw [restoredCellFieldTest_translate, preparedParentPhysicalCharge_translate α x s u]
  simp only [map_smul, smul_eq_mul, restoredCellFieldTest_charge]
  change HasSum (fun a => c * preparedParentCellSample d y a * φ.value ⟨(a 0 : ℝ), (a 1 : ℝ)⟩)
    (fermiPhase (chartFirstMajorana (infraredLabelFlavor α)) t *
      ((if preparedParentAnchorCharge s α = q.color i then 1 else 0) * φ.value y))
  have he : fermiPhase (chartFirstMajorana (infraredLabelFlavor α)) t *
      ((if preparedParentAnchorCharge s α = q.color i then 1 else 0) * φ.value y) =
      c * φ.value y := (mul_assoc _ _ _).symm
  rw [he]
  simpa only [JetLowFunction.jet_zero, mul_assoc, preparedParentCellSample] using hs

/-- The actual prepared charge component at a retained occurrence is
sampled with the same rows as the fast slots. Its finite displacement
stencil is summed before the parent response. -/
theorem preparedParentRetainedComponent_hasSum_of_radius_le (D : InfraredShellData) (j : ℕ) {l n : ℕ}
    (hR : chartCellSamplingRadius D l ≤ chartCellSamplingRadius D j) (q : Probe l n) (i : Fin n) (α : Fin 4) (F : PlaneField)
    (s : Fin 2) (u : Position) :
    let t := preparedParentCellAnchorEquiv (s, u)
    let d := chartCellSamplingRadius D j
    let φ := preparedParentCellPacket D (q.packet i) (q.color i)
    let y (v : Leg) := preparedParentChargeCellSite (q.color i) (v.1 + t)
    let c := fermiPhase (chartFirstMajorana (infraredLabelFlavor α)) t *
      (if preparedParentAnchorCharge s α = q.color i then 1 else 0)
    HasSum (fun a : Fin 2 → ℤ =>
      F.sum (fun v b => (b * chartMajoranaInverseEntry v.2 α) *
        (c * preparedParentCellSample d (y v) a *
          φ.value (⟨(a 0 : ℝ), (a 1 : ℝ)⟩ : ℂ))))
      (preparedParentRestoredCellFieldTest D q t i (preparedParentChargeComponent α F)) := by
  classical
  intro t d φ y c
  let R := preparedParentRestoredCellFieldTest D q t i
  have hr : R (preparedParentChargeComponent α F) =
      ∑ v ∈ F.support, (F v * chartMajoranaInverseEntry v.2 α) *
        R (preparedParentPhysicalCharge α v.1) := by
    simp only [preparedParentChargeComponent, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum, map_smul, smul_smul, smul_eq_mul]
  rw [hr]
  exact hasSum_sum (s := F.support) fun v _ =>
    (preparedParentRetainedCharge_hasSum_of_radius_le D j hR q i α v.1 s u).mul_left
      (F v * chartMajoranaInverseEntry v.2 α)

/-- The receiving sampler contains the next shell's packet radius. -/
theorem preparedParent_samplingRadius_succ_le (D : InfraredShellData) (j : ℕ) :
    chartCellSamplingRadius D (j + 1) ≤ chartCellSamplingRadius D j := by
  unfold chartCellSamplingRadius
  apply max_le_max
  · exact mul_le_mul_of_nonneg_left (jetKernelOneStep_scale_antitone D (Nat.le_succ _)) (by positivity)
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (max_le_max (Nat.le_succ _) le_rfl))

/-- The radius at the contraction also contains the outgoing packet.
Thus the stem of a retained occurrence uses the same interpolation
as a fast occurrence, with its charge restored at the selected anchor. -/
theorem preparedParentRetainedCharge_hasSum (D : InfraredShellData) (j : ℕ) {n : ℕ}
    (q : Probe (j + 1) n) (i : Fin n) (α : Fin 4) (x : Position)
    (s : Fin 2) (u : Position) :
    let t := preparedParentCellAnchorEquiv (s, u)
    let d := chartCellSamplingRadius D j
    let φ := preparedParentCellPacket D (q.packet i) (q.color i)
    let y := preparedParentChargeCellSite (q.color i) (x + t)
    let c := fermiPhase (chartFirstMajorana (infraredLabelFlavor α)) t *
      (if preparedParentAnchorCharge s α = q.color i then 1 else 0)
    HasSum (fun a : Fin 2 → ℤ => c * preparedParentCellSample d y a *
      φ.value (⟨(a 0 : ℝ), (a 1 : ℝ)⟩ : ℂ))
      (preparedParentRestoredCellFieldTest D q t i (preparedParentPhysicalCharge α x)) := by
  apply preparedParentRetainedCharge_hasSum_of_radius_le D j (preparedParent_samplingRadius_succ_le D j) q i α x s u

/-- The actual prepared charge component at a retained occurrence is
sampled with the same rows as the fast slots. Its finite displacement
stencil is summed before the parent response. -/
theorem preparedParentRetainedComponent_hasSum (D : InfraredShellData) (j : ℕ) {n : ℕ}
    (q : Probe (j + 1) n) (i : Fin n) (α : Fin 4) (F : PlaneField)
    (s : Fin 2) (u : Position) :
    let t := preparedParentCellAnchorEquiv (s, u)
    let d := chartCellSamplingRadius D j
    let φ := preparedParentCellPacket D (q.packet i) (q.color i)
    let y (v : Leg) := preparedParentChargeCellSite (q.color i) (v.1 + t)
    let c := fermiPhase (chartFirstMajorana (infraredLabelFlavor α)) t *
      (if preparedParentAnchorCharge s α = q.color i then 1 else 0)
    HasSum (fun a : Fin 2 → ℤ =>
      F.sum (fun v b => (b * chartMajoranaInverseEntry v.2 α) *
        (c * preparedParentCellSample d (y v) a *
          φ.value (⟨(a 0 : ℝ), (a 1 : ℝ)⟩ : ℂ))))
      (preparedParentRestoredCellFieldTest D q t i (preparedParentChargeComponent α F)) := by
  apply preparedParentRetainedComponent_hasSum_of_radius_le D j (preparedParent_samplingRadius_succ_le D j) q i α F s u

end TiltedIsing.Impl.Reference.GMT17Printed
