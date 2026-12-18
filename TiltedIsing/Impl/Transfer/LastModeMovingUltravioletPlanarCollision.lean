-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCollisionSum
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarProjection
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarChart
import Mathlib.Tactic

/-! # The whole planar collision correction in the ultraviolet vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter
open scoped Classical ENNReal Topology

/-- All planar terms rooted at the specified cell whose footprint
collides after projection have exponentially small absolute mass. The
small inputs are counted by their regular fibres and the other inputs
spend the planar size reserve (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuum_collidingMass_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C₁ : FirstStepFamilyConstants) :
    ∃ (B b c : ℝ),
      0 < B ∧ 0 < b ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ),
      ∀ (F : DressedDispersionSourceFastFamily) {ι : Type*} (D : FirstStepFamilyData ι C₁),
      p ≤ freeDimerPressure D.weights →
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (T : RGTorusShape) (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff),
        cut.cutoff.weights = D.weights →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (member : ι),
        (∀ u, D.covariance.kernel member u = dressedSourceFastSpatialMatrixElement F z u) →
      ∀ x : HexCoord,
    let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    let bad (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      x ∈ witnessFirstStepPlanarVacuumCells i ∧
        ¬ Set.InjOn q (witnessFirstStepPlanarVacuumCells i : Set HexCoord)
    (∑' i : {i // bad i}, ENNReal.ofReal ‖lastMode_movingPlanarVacuumRootTerm Q L M D member x i.val‖) ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-c * Real.sqrt (T.scale : ℝ))) := by
  obtain ⟨L₀, patch, B₁, b₁, c₁, hB₁, hb₁, hc₁, hfibres⟩ :=
    lastMode_movingVacuum_collidingSum_uniform_of_pressureFloor A hexistence hparity p hp C₁
  obtain ⟨a, ha, hproj⟩ := lastMode_movingPlanarVacuum_collidingMass_le_fibres A
  obtain ⟨B₂, b₂, η, hB₂, hb₂, hη, htail⟩ :=
    lastMode_movingPlanarVacuum_uniform_of_pressureFloor A hexistence hparity p hp C₁
  let c₀ := c₁ / Real.sqrt (6 * A.shapeConstant)
  have hden : 0 < 6 * A.shapeConstant := mul_pos (by norm_num) A.shapeConstant_pos
  have hc₀ : 0 < c₀ := div_pos hc₁ (Real.sqrt_pos.mpr hden)
  let c := min c₀ (2 * η * a)
  let b := min b₁ b₂
  refine ⟨B₁ + B₂, b, c, add_pos hB₁ hB₂, lt_min hb₁ hb₂,
    lt_min hc₀ (by positivity), ?_⟩
  filter_upwards [hfibres, htail, eventually_ge_atTop (0 : ℝ)] with β hfibres htail hβ₀
  intro hβ ξ hξ Q F ι D hpressure L M T hT cut hcut y hy₀ hy₁ hy₂ z member hker x q bad
  let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
  let val (i : I) := ENNReal.ofReal ‖lastMode_movingPlanarVacuumRootTerm Q L M D member x i‖
  let small (i : I) := ∀ j, (rgPlanarPatternSize (i.2 j).1 : ℝ) < a * (T.scale : ℝ)
  let size (i : I) := ∑ j, (2 * (rgPlanarPatternSize (i.2 j).1 : ℝ))
  let N : ℝ := T.scale
  have hN : 1 ≤ N := by
    have h : 1 ≤ T.scale.val := T.scale.property
    change (1 : ℝ) ≤ (T.scale.val : ℝ)
    exact_mod_cast h
  have hsmall := (hproj T hT β hβ ξ hξ x val).trans (by
    simpa only [val, lastMode_movingPlanarVacuumRootTerm_eq_of_patchChoice
      Q L₀ L (patch D.weights) M D member x] using
      hfibres hβ ξ hξ Q F D hpressure hT cut hcut y hy₀ hy₁ hy₂ z member hker x)
  have hlarge : (∑' i : {i // bad i ∧ ¬ small i}, val i.val) ≤
      ENNReal.ofReal (Real.exp (-η * (2 * a * N)) * (B₂ * Real.exp (-b₂ * Real.rpow β (2 / 5)))) := by
    let tail (i : I) := if 2 * a * N ≤ size i then val i else 0
    have htail' : (∑' i : I, tail i) ≤
        ENNReal.ofReal (Real.exp (-η * (2 * a * N)) * (B₂ * Real.exp (-b₂ * Real.rpow β (2 / 5)))) := by
      have h := (htail hβ ξ hξ Q D hpressure member x L M).2.2 (2 * a * N)
      simpa only [tail, val, size] using h
    refine le_trans ?_ htail'
    have he (i : {i // bad i ∧ ¬ small i}) : val i.val = tail i.val := by
      have h := i.property.2
      unfold small at h
      push_neg at h
      obtain ⟨j, hj⟩ := h
      apply (ite_eq_left ?_).symm
      exact (by nlinarith only [hj] : 2 * a * N ≤ 2 * (rgPlanarPatternSize (i.val.2 j).1 : ℝ)).trans
        (Finset.single_le_sum (f := fun k => (2 : ℝ) * (rgPlanarPatternSize (i.val.2 k).1 : ℝ))
          (fun _ _ => by positivity) (Finset.mem_univ j))
    rw [tsum_congr he]
    exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective tail
  have hsplit :
      (∑' i : {i // bad i}, val i.val) =
        (∑' i : {i // small i ∧ bad i}, val i.val) + ∑' i : {i // bad i ∧ ¬ small i}, val i.val := by
    let e : {i // bad i} ≃ {i // small i ∧ bad i} ⊕ {i // bad i ∧ ¬ small i} :=
      { toFun := fun i => if h : small i.val then .inl ⟨i.val, h, i.property⟩
          else .inr ⟨i.val, i.property, h⟩
        invFun := Sum.elim (fun i => ⟨i.val, i.property.2⟩) (fun i => ⟨i.val, i.property.1⟩)
        left_inv := by intro i; dsimp only; split <;> rfl
        right_inv := by
          intro i
          cases i with
          | inl i => exact dif_pos i.property.1
          | inr i => exact dif_neg i.property.2 }
    rw [← e.symm.tsum_eq (fun i : {i // bad i} => val i.val), Summable.tsum_sum ENNReal.summable ENNReal.summable]
    rfl
  rw [hsplit]
  refine (add_le_add hsmall hlarge).trans ?_
  have hβpow : 0 ≤ Real.rpow β (2 / 5) := Real.rpow_nonneg hβ₀ _
  have htemp {r : ℝ} (hr : b ≤ r) :
      Real.exp (-r * Real.rpow β (2 / 5)) ≤ Real.exp (-b * Real.rpow β (2 / 5)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) hβpow)
  have hshape : Real.exp (-c₁ * Real.sqrt (N / (6 * A.shapeConstant))) ≤
      Real.exp (-c * Real.sqrt N) := by
    rw [Real.sqrt_div (by positivity : 0 ≤ N)]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c₀ (2 * η * a))) (Real.sqrt_nonneg N)
    dsimp only [c₀] at h
    linarith only [h, show -c₁ * (√N / √(6 * A.shapeConstant)) =
      -(c₁ / √(6 * A.shapeConstant)) * √N by ring]
  have hsize : Real.exp (-η * (2 * a * N)) ≤ Real.exp (-c * Real.sqrt N) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul (min_le_right c₀ (2 * η * a))
      (Real.sqrt_le_self_iff.mpr (Or.inr hN)) (Real.sqrt_nonneg N) (by positivity : 0 ≤ 2 * η * a)
    dsimp only [c]
    linarith only [h]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ B₁ * Real.exp (-b * Real.rpow β (2 / 5)) * Real.exp (-c * Real.sqrt N) +
        Real.exp (-c * Real.sqrt N) * (B₂ * Real.exp (-b * Real.rpow β (2 / 5))) :=
      add_le_add (mul_le_mul
        (mul_le_mul_of_nonneg_left (htemp (min_le_left _ _)) hB₁.le) hshape (by positivity) (by positivity))
        (mul_le_mul hsize (mul_le_mul_of_nonneg_left (htemp (min_le_right _ _)) hB₂.le)
          (by positivity) (by positivity))
    _ = _ := by dsimp only [N]; ring

/-- The whole collision bound for a single moving dispersion family. -/
theorem lastMode_movingPlanarVacuum_collidingMass_le_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (F : DressedDispersionSourceFastFamily)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) :
    ∃ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (B b c : ℝ),
      0 < B ∧ 0 < b ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ),
      ∀ (T : RGTorusShape) (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff),
        cut.cutoff.weights = D.weights →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (member : ι),
        (∀ u, D.covariance.kernel member u = dressedSourceFastSpatialMatrixElement F z u) →
      ∀ x : HexCoord,
    let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    let bad (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      x ∈ witnessFirstStepPlanarVacuumCells i ∧
        ¬ Set.InjOn q (witnessFirstStepPlanarVacuumCells i : Set HexCoord)
    (∑' i : {i // bad i}, ENNReal.ofReal ‖lastMode_movingPlanarVacuumRootTerm Q L M D member x i.val‖) ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-c * Real.sqrt (T.scale : ℝ))) := by
  obtain ⟨B, b, c, hB, hb, hc, hmass⟩ :=
    lastMode_movingPlanarVacuum_collidingMass_uniform_of_pressureFloor A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C₁
  obtain ⟨L, M, _⟩ :=
    lastMode_movingVacuum_collidingSum_le_of_externalInputs A hexistence hparity F D
  refine ⟨L, M, B, b, c, hB, hb, hc, ?_⟩
  filter_upwards [hmass] with β hmass
  intro hβ ξ hξ Q
  exact hmass hβ ξ hξ Q F D le_rfl L M

end TiltedIsing.Impl.Transfer
