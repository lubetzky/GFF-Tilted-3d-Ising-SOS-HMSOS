-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleMarkedInsertion
public import TiltedIsing.Impl.RG.RGMarkedLabels
import TiltedIsing.Impl.RG.HmsosRgAssemblyTorus
import TiltedIsing.Impl.RG.RGMarkedFatUnionLemma
import TiltedIsing.Impl.RG.RGMarkedFatSupports

/-! # Fat geometry of actual interface marked unions -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
open scoped Classical

noncomputable section

/-- The geometric error of the six-class interface witness family at the doubled budget. -/
def interfaceRgWitnessGeometryError {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) : ℝ :=
  70 / historyRadius β + 32 * (interfaceWitnessConstantOf U *
    (historyThinThreshold β + historyLength β / interfaceHistoryBudget β))

/-- The error of a marked union after merging its witness and fat constituents. -/
def interfaceRgMarkedGeometryError {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) : ℝ :=
  64 * interfaceRgWitnessGeometryError U β + 32 * historyThinThreshold β

theorem interfaceRgMarkedGeometryError_tendsto {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    Tendsto (interfaceRgMarkedGeometryError U) atTop (𝓝 0) := by
  have hR : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  have hi := (tendsto_inv_atTop_zero.comp hR).const_mul (70 : ℝ)
  have hd : Tendsto historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  have hLB : Tendsto (fun β => historyLength β / historyBudget β) atTop (𝓝 0) := by
    simpa only [historyLength, historyBudget, witnessLength, witnessBudget, witnessPowerScale,
      Real.sqrt_eq_rpow] using witnessScale_ratios.2.2.2.2.1
  have hLI : Tendsto (fun β => historyLength β / interfaceHistoryBudget β) atTop (𝓝 0) := by
    have h := hLB.const_mul (1 / 2 : ℝ)
    simp only [mul_zero] at h
    refine h.congr fun β => ?_
    simp only [interfaceHistoryBudget, div_eq_mul_inv, mul_inv_rev]
    ring
  unfold interfaceRgMarkedGeometryError interfaceRgWitnessGeometryError
  simpa only [div_eq_mul_inv, mul_zero, add_zero, Function.comp_def] using
    ((hi.add (((hd.add hLI).const_mul (interfaceWitnessConstantOf U)).const_mul 32)).const_mul
      64).add (hd.const_mul 32)

/-- A witness in the shared interface family is fat at the uniform witness scales. -/
theorem interfaceRgMarkedFamily_isFat {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {β : ℝ} (hβ : 0 < β) (hR : 2 ≤ historyRadius β) {n Θ₁ Θ₂ : ℕ+}
    (T : RGTorusShape) (hshape : T = hmsosRgTorusShape n Θ₁ Θ₂)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : RGTorusPattern T) (hP : P ∈ interfaceRgMarkedFamily U β T hL)
    (ε r : {x : ℝ // 0 < x}) (hε : ε.1 = interfaceRgWitnessGeometryError U β)
    (hr : r.1 = historyRadius β / 2) : rgIsFatTorusPattern T P ε r := by
  obtain ⟨_, root, p, hp⟩ := (Finset.mem_filter.mp hP).2
  have hδ : 0 ≤ interfaceWitnessConstantOf U *
      (historyThinThreshold β + historyLength β / interfaceHistoryBudget β) := by
    have := interfaceWitnessConstantOf_nonneg U
    have := interfaceHistoryBudget_nonneg β
    unfold historyThinThreshold historyLength
    positivity
  have h := p.isFatTorus hR hδ
  rw [hp] at h
  rcases ε with ⟨ε, hεpos⟩
  rcases r with ⟨r, hrpos⟩
  dsimp only at hε hr
  subst ε
  subst r
  exact hmsosRgFatPattern_of_shape n Θ₁ Θ₂ T hshape hL P _ _ h

/-! ## Statement (§4 [`sec:model-grassmann`], fat geometry)
The nonzero fat part of the actual marked insertion is the support predicate.
The geometric conclusion has radius `historyRadius β / 2` and the displayed
error from the six-class witnesses and the thin remainder. The shape and period
arguments identify the standard physical torus with its RG carrier.
-/

/-- Every nonzero fat allocation of the interface marked insertion has fat support,
including winding unions. -/
theorem interfaceRgMarkedFatPart_isFat {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ → ∀ (T : RGTorusShape)
      (hshape : T = hmsosRgTorusShape n Θ₁ Θ₂)
      (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
      (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (P : RGTorusPattern T),
      let ct := fun Q => (interfaceRgChosenThinEnvelope U hn β β T hL Q).toReal
      let cf := fun Q => (interfaceRgChosenFatEnvelope U hn β β T hL Q).toReal
      rgMarkedFatPart ct cf (interfaceRgMarkedFamily U β T hL) root s (historyThinThreshold β) P.1 ≠ 0 →
      ∃ ε r : {x : ℝ // 0 < x}, ε.1 = interfaceRgMarkedGeometryError U β ∧
        r.1 = historyRadius β / 2 ∧ rgIsFatTorusPattern T P ε r := by
  obtain ⟨β₀, hfam⟩ := interfaceRgMarkedFamily_mem_of_fatEnvelope U
  have hRlim : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  obtain ⟨β₁, hRad⟩ := eventually_atTop.mp (hRlim.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨max β₀ (max 1 β₁), ?_⟩
  intro β hβ n Θ₁ Θ₂ hn hs hs₂ T hshape hL root s P ct cf hP
  have hβp : 0 < β := zero_lt_one.trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
  have hR := hRad β ((le_max_right _ _).trans ((le_max_right _ _).trans hβ))
  have hδ : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβp.le _
  have hε : 0 < interfaceRgWitnessGeometryError U β := by
    unfold interfaceRgWitnessGeometryError
    have hRp : 0 < historyRadius β := by linarith
    have hL : 0 ≤ historyLength β := by unfold historyLength; positivity
    have hB := interfaceHistoryBudget_nonneg β
    have hC := interfaceWitnessConstantOf_nonneg U
    positivity
  let ε : {x : ℝ // 0 < x} := ⟨interfaceRgWitnessGeometryError U β, hε⟩
  let r : {x : ℝ // 0 < x} := ⟨historyRadius β / 2, by linarith⟩
  obtain ⟨W, C, G, hW, _, _, hWU, hC, hGC, hGmass, _, hFf⟩ :=
    rgMarkedFatPart_ne_zero ct cf _ root s (historyThinThreshold β) P.1 hP
  have hCsz := rgMarkedOverlapFamily_size_le hC
  have hCszN : ∑ Q ∈ C, rgTorusPatternSize Q ≤ P.1.card := by exact_mod_cast hCsz
  have hWsz : rgTorusPatternSize W ≤ P.1.card := Finset.card_le_card hWU
  have hU : P.1 = W.1 ∪ ((C \ G) ∪ G).biUnion (fun Q => Q.1) := by
    rw [Finset.sdiff_union_of_subset hGC]
    exact hC.2.2.2.symm
  have hsize : rgTorusPatternSize W + ∑ Q ∈ C \ G, rgTorusPatternSize Q ≤ 2 * P.1.card := by
    have : ∑ Q ∈ C \ G, rgTorusPatternSize Q ≤ ∑ Q ∈ C, rgTorusPatternSize Q :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    omega
  have hfat : ∀ Q ∈ insert W (C \ G), rgIsFatTorusPattern T Q ε r := by
    intro Q hQ
    apply interfaceRgMarkedFamily_isFat U hβp hR T hshape hL Q _ ε r rfl rfl
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · exact hW
    · apply hfam β ((le_max_left _ _).trans hβ) hn hs hs₂ β T hL Q
      intro he
      exact hFf Q hQ (by simp [cf, he])
  exact ⟨_, _, rfl, rfl, rgMarkedUnion_isFat P W (C \ G) G _ hδ ε r hU hsize hGmass.le hfat⟩

end
end TiltedIsing.Impl.RG
end
