-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPhysicalCompletion
public import TiltedIsing.Impl.RG.CoefficientRgStatementCarriers
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliarySectorGas
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMatching
import TiltedIsing.Impl.RG.InterfaceRgAdmissiblePhysicalCompletion
import TiltedIsing.Impl.Sos.HistoryScales

/-! # Actual signed lift-first completions on the selected physical torus -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)

/-- The real matchingwise polynomial equals the absolutely summable
signed family sum of the revised auxiliary gas, including frozen sectors. -/
theorem auxiliaryLiftFirstRgSectorCompletion_eq_sectorGas :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector)
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
      (T : RGTorusShape), ∀ (hperiod : rgPeriodLattice T.basis =
        diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂),
      let S := U.sectorEquiv s
      let gas := auxiliaryLiftFirstSectorGasPresentation U s t
      let Z := rgTorusPatternCompletion (auxiliaryLiftFirstRgSectorCoefficient U s t β L hL R hR T hperiod)
        (interfaceRgMatchingEdges T S.n S.Θ₁ S.Θ₂ hperiod S.matching)
      Summable (fun F => ‖gas.weight F‖) ∧ Z = ∑' F, gas.weight F := by
  obtain ⟨t₀, h₀⟩ := interfaceLiftFirstAuxiliaryPrimitive_eq_rgCompletion U
  obtain ⟨t₁, h₁⟩ := interfaceLiftFirstAuxiliaryPrimitive_eq_sectorGas U
  obtain ⟨t₂, h₂⟩ := interfaceLiftFirstRgSectorCompletion_pos U
  refine ⟨max t₀ (max t₁ t₂), ?_⟩
  intro t ht s β L hL R hR T hperiod S gas Z
  have he := h₀ t ((le_max_left _ _).trans ht) s β L hL R hR T hperiod
  obtain ⟨hs, hg⟩ := h₁ t ((le_max_left t₁ t₂).trans ((le_max_right t₀ _).trans ht)) s
  have hz : 0 < Z := h₂ t ((le_max_right t₁ t₂).trans ((le_max_right t₀ _).trans ht))
    s β L hL R hR T hperiod
  have heq : ENNReal.ofReal Z = ENNReal.ofReal (∑' F, gas.weight F) := he.symm.trans hg
  have hpos : 0 < ENNReal.ofReal Z := ENNReal.ofReal_pos.mpr hz
  rw [heq] at hpos
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal hz.le, ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp hpos).le] at hreal
  exact ⟨hs, hreal⟩

-- Statement (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; §6.5.1 [`sec:interface-rooting`]).
-- At the prescribed scales and on the whole selected sector, the revised
-- matchingwise completion equals the real signed gas sum and gives the
-- physical image mass. The temperature threshold is uniform in the torus
-- selector and all its prescribed matchings.
theorem interfaceImageMass_eq_liftFirstRgCompletion_on_selectedTorus :
    ∀ᶠ β : ℝ in atTop, ∀ (F : RGAdmissible (ℝ × ℝ)) {n a b : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (hd : (n, a, b) ∈ F.diagonalTori),
      let T := coefficientRgSelectedDiagonalTorus F n a b hd
      let hΛ := coefficientRgSelectedDiagonalTorus_lattice F n a b hd
      let L := ⌈β ^ (1 / 10 : ℝ)⌉₊
      let R : ℝ := (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℕ)
      ∃ (hL : 2 ≤ L) (hR : 2 ≤ R), ∀ M : RootingVolumeTorusTiling n a b,
        let S := interfaceMatchingSectorOf n a b hn M.val
        let s := U.sectorEquiv.symm S
        let hperiod : rgPeriodLattice T.basis =
            diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ := by
          rw [Equiv.apply_symm_apply]
          exact hΛ
        let gas := auxiliaryLiftFirstSectorGasPresentation U s β
        let Z := rgTorusPatternCompletion (auxiliaryLiftFirstRgSectorCoefficient U s β β L hL R hR T hperiod)
          (coefficientRgPhysicalSectorEquiv n a b hΛ M).val.val
        Summable (fun B => ‖gas.weight B‖) ∧ Z = ∑' B, gas.weight B ∧
          ENNReal.ofReal Z = interfaceImageMass U β hn M := by
  obtain ⟨t₀, h₀⟩ := interfaceImageMass_eq_liftFirstRgSectorCompletion U
  obtain ⟨t₁, h₁⟩ := auxiliaryLiftFirstRgSectorCompletion_eq_sectorGas U
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop t₁, historyScales 1 (by norm_num)]
    with β ht₀ ht₁ hscales
  intro F n a b hn hd T hΛ L R
  have hR : 2 ≤ R := hscales.2.2.2.2.2.1
  have hlen := hscales.2.2.2.2.2.2.1
  rw [one_mul] at hlen
  change R ^ 2 ≤ (L : ℝ) at hlen
  have hL : 2 ≤ L := by
    exact_mod_cast (show (2 : ℝ) ≤ (L : ℝ) by nlinarith)
  refine ⟨hL, hR, ?_⟩
  intro M S s hperiod gas Z
  have hS : U.sectorEquiv s = S := Equiv.apply_symm_apply _ _
  have he : interfaceRgMatchingEdges T (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
      hperiod (U.sectorEquiv s).matching = (coefficientRgPhysicalSectorEquiv n a b hΛ M).val.val := by
    let edges (D : InterfaceMatchingSector)
        (hD : rgPeriodLattice T.basis = diagonalLattice D.n D.Θ₁ D.Θ₂) :=
      interfaceRgMatchingEdges T D.n D.Θ₁ D.Θ₂ hD D.matching
    have hinvariant (D : InterfaceMatchingSector) (hD : D = S)
        (hd : rgPeriodLattice T.basis = diagonalLattice D.n D.Θ₁ D.Θ₂) :
        edges D hd = edges S hΛ := by
      subst D
      rfl
    change edges (U.sectorEquiv s) hperiod = _
    rw [hinvariant (U.sectorEquiv s) hS hperiod]
    change interfaceRgMatchingEdges T n a b hΛ M.val = _
    have h := interfaceRgMatchingEdges_eq_physicalSector hΛ M
    rwa [sosPhysicalImageReference_descend M] at h
  have hm := h₀ β ht₀ hn M β L hL R hR T hperiod
  obtain ⟨habs, hgas⟩ := h₁ β ht₁ s β L hL R hR T hperiod
  rw [he] at hm hgas
  exact ⟨habs, hgas, hm.symm⟩

end
end TiltedIsing.Impl.RG
