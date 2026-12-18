-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedSpatialCompensatedSeed
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreMass
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedOrdinaryWords
public import TiltedIsing.Impl.RG.SelectedScalarAllocatedTuple
import TiltedIsing.Impl.RG.FiniteWindowStagedSeminorm
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedOrdinaryWords
import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeReceivingGrouping
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedEnvelope

/-! # The ordinary seed table on the full physical algebra -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Packet3

/-- Group the actual signed compensated seed by its ordered labels and
return its full read together with the original weighted mass budget. -/
theorem finiteWindowFullSeedRows_with_fibres_of_compensatedPrice
    (w : Window) (hLarge : 1 ≤ w.L) (g H κ : ℝ) (hH : 1 ≤ H) (hκ : 0 ≤ κ)
    (E : AuxiliaryCompensatedWord → ℝ≥0∞) (cap : ℝ≥0∞) (hCapFin : cap < ⊤)
    (hE : (∑' i, E i) ≤ cap) :
    let c := packet7InitialRadius w.D
    let T := c / 2 * w.L
    let z := zAt w g 0
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    (∀ i, ENNReal.ofReal (H ^ auxiliaryCompensatedDegree i) *
      (∫⁻ x, referenceUV_torusSteinerWeight T κ x
        ∂(auxiliaryCompensatedMeasure w g T z i).variation) ≤ E i) →
    letI : Fact (0 < (1 : ℝ)*T) := ⟨by simpa only [one_mul] using (Fact.out : 0 < T)⟩
    ∃ v : ∀ y : SectorWord 0, VM y.1 0,
      nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ H 1 1
        (fun y => selectedPlaneDirections ∘ y.2.1) v ≤ cap ∧
      (∀ q E, MeasurableSet E →
        HasSum (fun i : auxiliaryCompensatedSectorWord ⁻¹' {q} =>
          (cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
            (show auxiliaryCompensatedSectorWord i.val = q from i.property))
            (auxiliaryCompensatedMeasure w g T z i.val)) E) (v q E)) ∧
      (∀ u, HasSum (fun p : SelectedScalarInputWord => (basis _).coord u
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) Fin.elim0
          (v ⟨p.1.val,p.2,Fin.elim0⟩)))
        ((basis _).coord u (gmt20NativeShellInput (packet7C3Parameters w.D)
          c w.L z (ordinary w g 0 w.L)))) := by
  classical
  intro c T z hPrice
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : Fact (0 < (1 : ℝ) * T) := ⟨by simpa only [one_mul] using (Fact.out : 0 < T)⟩
  let p (i : AuxiliaryCompensatedWord) : SelectedScalarInputWord :=
    ⟨⟨auxiliaryCompensatedDegree i, auxiliaryCompensatedDegree_even i,
      by cases i <;> simp [auxiliaryCompensatedDegree]⟩,
      fun l => (auxiliaryCompensatedColors i l, JetMultiIndex.zero)⟩
  let label (i : AuxiliaryCompensatedWord) := groupedReceivingLabel Fin.elim0 (p i)
  let row (i : AuxiliaryCompensatedWord) := auxiliaryCompensatedMeasure w g T z i
  let dirs (y : SectorWord 0) := selectedPlaneDirections ∘ y.2.1
  have hDir (i) : dirs (label i) = fun _ => [] := by
    funext l
    change selectedPlaneDirections (auxiliaryCompensatedColors i l, JetMultiIndex.zero) = []
    simp [selectedPlaneDirections, JetMultiIndex.zero]
  let mass := nativeJetFamilyMass (fun i => (label i).1) T κ H 1 1 (fun i => dirs (label i)) row
  have hMass : mass ≤ cap := by
    refine (ENNReal.tsum_le_tsum fun i => ?_).trans hE
    change nativeJetMass T κ H 1 1 (dirs (label i)) (row i) ≤ E i
    rw [hDir]
    simp only [nativeJetMass, Real.sqrt_one, one_pow, mul_one, one_mul, div_one, one_smul,
      label, groupedReceivingLabel, p, row]
    exact hPrice i
  have hFin := hMass.trans_lt hCapFin
  obtain ⟨v, hSet, hv⟩ := finiteWindowPreparedFibreMass_of_gradedRows T κ H 1 1
    hκ (zero_lt_one.trans_le hH) one_pos label (fun i => (p i).1.property.2)
    (fun i => dirs (label i)) row (fun _ => rfl) hFin
  have hVar : (∑' i, (row i).variation univ) < ⊤ := by
    refine (ENNReal.tsum_le_tsum fun i => ?_).trans_lt (hE.trans_lt hCapFin)
    let : Nonempty (Slots (auxiliaryCompensatedDegree i) 0) := ⟨.inl ⟨0, (p i).1.property.2⟩⟩
    have hField : 1 ≤ ENNReal.ofReal (H ^ auxiliaryCompensatedDegree i) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hH)
    have hWeight (x : Pos (auxiliaryCompensatedDegree i) 0) :
        1 ≤ referenceUV_torusSteinerWeight T κ x :=
      referenceUV_torusSteinerWeight_one_le T κ hκ x
    rw [← lintegral_one]
    have hSpatial := lintegral_mono (μ := (row i).variation) hWeight
    exact (hSpatial.trans (le_mul_of_one_le_left' hField)).trans (hPrice i)
  let U (y : SelectedScalarInputWord) := v (groupedReceivingLabel Fin.elim0 y)
  have hRead (u) : HasSum (fun y : SelectedScalarInputWord =>
      (basis _).coord u (finiteWindowTransferWord w (Prod.fst ∘ y.2)
        (selectedPlaneDirections ∘ y.2) Fin.elim0 (U y)))
      ((basis _).coord u (gmt20NativeShellInput (packet7C3Parameters w.D)
        c w.L z (ordinary w g 0 w.L))) := by
    let test (y : SectorWord 0) (V : VM y.1 0) := (basis _).coord u
      (finiteWindowTransferWord w (Prod.fst ∘ y.2.1) (dirs y) Fin.elim0 V)
    have hGroup : HasSum (fun y => test y (v y)) (∑' i, test (label i) (row i)) := by
      simpa only [test, finiteWindowTransferWord_coord, Finset.univ_eq_empty, Finset.prod_empty,
        one_mul, mul_one, c, T, stagedFieldUnit, dirs] using (finiteWindowGroupedProfileCoord_hasSum_of_mass
          c w.L T κ H 1 1 hκ (zero_lt_one.trans_le hH) one_pos (stagedFieldUnit w) u
          label (fun i => (p i).1.property.2) row v (fun _ _ => (1 : ℂ)) (fun _ => 1)
          (fun _ => measurable_const) (by simp) hFin hv hSet).1
    have hZero (y : SectorWord 0) : test y 0 = 0 := by
      simp only [test, finiteWindowTransferWord_zero, map_zero]
    have hGrouped := groupedReceiving_hasSum_on_vertexIndex Fin.elim0 p row v hSet test hZero _ hGroup
    have hCoord := finiteWindow_auxiliaryCompensatedWord_coord_hasSum_of_mass w hLarge g
      ⟨w.L, w.pos⟩ hVar u
    have hTest (i : AuxiliaryCompensatedWord) : test (label i) (row i) =
        (basis _).coord u (nativeSuccessorPairedJetWord c w.L T (stagedFieldUnit w)
          (auxiliaryCompensatedColors i) (fun _ => []) (row i)) := by
      unfold test
      rw [hDir, show (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 from Subsingleton.elim _ _]
      exact congrArg ((basis _).coord u)
        (finiteWindowTransferWord_zeroTransfer_eq_paired (m := 0) w
          (auxiliaryCompensatedColors i) (fun _ => []) (row i))
    rw [(hCoord.congr_fun hTest).tsum_eq] at hGrouped
    exact hGrouped
  exact ⟨v, hv.trans hMass, hSet, hRead⟩

/-- The full transfer and the weighted mass of the grouped compensated seed. -/
theorem finiteWindowFullSeedRows_of_compensatedPrice
    (w : Window) (hLarge : 1 ≤ w.L) (g H κ : ℝ) (hH : 1 ≤ H) (hκ : 0 ≤ κ)
    (E : AuxiliaryCompensatedWord → ℝ≥0∞) (cap : ℝ≥0∞) (hCapFin : cap < ⊤)
    (hE : (∑' i, E i) ≤ cap) :
    let c := packet7InitialRadius w.D
    let T := c / 2 * w.L
    let z := zAt w g 0
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    (∀ i, ENNReal.ofReal (H ^ auxiliaryCompensatedDegree i) *
      (∫⁻ x, referenceUV_torusSteinerWeight T κ x
        ∂(auxiliaryCompensatedMeasure w g T z i).variation) ≤ E i) →
    letI : Fact (0 < (1 : ℝ)*T) := ⟨by simpa only [one_mul] using (Fact.out : 0 < T)⟩
    ∃ v : ∀ y : SectorWord 0, VM y.1 0,
      nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ H 1 1
        (fun y => selectedPlaneDirections ∘ y.2.1) v ≤ cap ∧
      ∀ u, HasSum (fun p : SelectedScalarInputWord => (basis _).coord u
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) Fin.elim0
          (v ⟨p.1.val,p.2,Fin.elim0⟩)))
        ((basis _).coord u (gmt20NativeShellInput (packet7C3Parameters w.D)
          c w.L z (ordinary w g 0 w.L))) := by
  intro c T z hPrice
  obtain ⟨v,hMass,_,hRead⟩ :=
    finiteWindowFullSeedRows_with_fibres_of_compensatedPrice w hLarge g H κ hH hκ E cap
      hCapFin hE hPrice
  exact ⟨v,hMass,hRead⟩

/-- The full physical seed tables have one linear mass budget on a coupling
disc. The available spatial reserve is chosen before the degree weight. -/
theorem selectedFiniteWindowFullSeedRows_linear
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ κ ρ : ℝ, 0 ≤ κ → κ ≤ κ₀ → 1 ≤ ρ →
      ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let D := packet7C3SelectedChart P i
          let w : Window := ⟨D,L,hL,M⟩
          let c := packet7InitialRadius D
          let T := c/2*L
          letI : Fact (0 < (1 : ℝ)*T) := ⟨by simpa only [one_mul] using
            (mul_pos (packet7InitialRadius_half_pos D) hL : 0 < T)⟩
          ∃ v : ∀ y : SectorWord 0, VM y.1 0,
            nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ ρ 1 1
              (fun y => selectedPlaneDirections ∘ y.2.1) v ≤ ENNReal.ofReal (C*|g|) ∧
            ∀ u, HasSum (fun p : SelectedScalarInputWord => (basis _).coord u
              (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
                Fin.elim0 (v ⟨p.1.val,p.2,Fin.elim0⟩)))
              ((basis _).coord u (gmt20NativeShellInput (packet7C3Parameters D)
                c L (zAt w g 0) (ordinary w g 0 L))) := by
  obtain ⟨κ₀,hκ₀,hSeed⟩ := selectedFiniteWindowCalibratedOrdinarySteinerMass_withSpatialReserve P
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ ρ hκ hκ₀' hρ
  obtain ⟨C,d,hC,hd,hPrice⟩ := hSeed ρ hρ
  refine ⟨C,d,hC,hd,?_⟩
  intro i g hg
  obtain ⟨E,hE,hTail⟩ := hPrice i g hg
  filter_upwards [hTail,eventually_ge_atTop (1 : ℝ)] with L hTail hLarge
  intro hL
  filter_upwards [hTail hL] with M hPrice
  intro D w c T
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  apply finiteWindowFullSeedRows_of_compensatedPrice w hLarge g ρ κ hρ hκ E _
    ENNReal.ofReal_lt_top hE
  intro q
  have hPos : 0 < auxiliaryCompensatedDegree q := by
    cases q <;> simp [auxiliaryCompensatedDegree]
  let : Nonempty (Slots (auxiliaryCompensatedDegree q) 0) := ⟨.inl ⟨0,hPos⟩⟩
  exact (mul_le_mul' le_rfl (lintegral_mono (referenceTorus_torusSteinerWeight_mono T hκ₀'))).trans
    (hPrice.2 T q)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
