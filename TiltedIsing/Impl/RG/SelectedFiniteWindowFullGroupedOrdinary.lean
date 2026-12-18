-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedKineticLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowFullTransferOrder
import TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorKinetic
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant
import TiltedIsing.Impl.RG.DressedReferenceParity
import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import all TiltedIsing.Impl.Reference.ReceivingParity

/-! # Full-coordinate resummation of the ordinary retained cuts -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open PlaneContract

/-- At the physical period, the signed sum over all positive retained cuts gives
the next raw ordinary potential on every nonempty conserving coordinate.
The entire family is priced before field division and kinetic subtraction. -/
theorem finiteWindowOrdinary_rawCoord_hasSum_of_fullGroupedCuts
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ R : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    [Fact (0 < R * (packet7InitialRadius w.D / 2 * w.L))]
    (U : SelectedPlaneWords) (hU : ∀ y : SelectedScalarInputWord,
      IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*w.L
    let z := zAt w g j
    let b := basis (irDim c w.L)
    let X := gmt20NativeShellInput P c w.L z (ordinary w g j w.L)
    let C := P.shellCovariance c w.L j z
    let Y (v : SelectedScalarInputWord) :=
      finiteWindowTransferWord w (Prod.fst ∘ v.2) (selectedPlaneDirections ∘ v.2) Fin.elim0
        (U v.1.val 0 v.2 Fin.elim0)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let d (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let ν (p : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j w.L) U p.2
    let cut (p : I) := b.coord u (finiteWindowTransferWord w (K p).colors (d p) Fin.elim0 (ν p))
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1) →
    (∀ v, HasSum (fun y => b.coord v (Y y)) (b.coord v X)) →
    scalarPart (ordinary w g j w.L) = 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    nativeJetFamilyMass (fun p : I => (K p).degree) T κ ρ R R d ν < ⊤ →
    HasSum cut (b.coord u (ordinary w g (j+1) w.L)) := by
  classical
  intro c P T z b X C Y I K d ν cut hNeutral hY hScalar hVac hMass
  let hFinite (p : I) : IsFiniteMeasure (ν p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ hR
      (K p).degree_pos (d p) (ν p) ((ENNReal.le_tsum p).trans_lt hMass)
  have hDir (p : I) (l : Fin (K p).degree) : (d p l).length ≤ 2 :=
    selectedPlaneDirections_length_le_two
      ((p.2.1 ((K p).pick (.inr (.inr l))).1).2 ((K p).pick (.inr (.inr l))).2)
  obtain ⟨E, hE, hBound⟩ := finiteWindowTransferWord_coord_envelope_of_mass w
    (fun p : I => (K p).degree) κ ρ R R hκ hρ hR u hu (fun p => (K p).colors) d hDir ν hMass
  have hAbs : Summable (fun p : I => ‖cut p‖) :=
    tsum_enorm_ne_top_iff_summable_norm.mp
      ((ENNReal.tsum_le_tsum (hBound (Fin.elim0 : Fin 0 → ℤ × ℤ))).trans_lt hE).ne
  have hX : scalarPart (substitute X) = 0 := by
    rw [scalarPart_substitute]
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero P c w.L z _ hScalar
  have hEven : parityMap _ (splitAlg (substitute X)) = splitAlg (substitute X) := by
    have h := packet9ReferenceSubstitute_even
      (packet9ReferenceShellInput_even w.D w.L z (finiteWindowOrdinary_even w g w.L j))
    change parityMap _ (substitute X) = substitute X at h
    unfold splitAlg
    rw [Packet7R1.parityMap_exteriorMap, h]
  obtain ⟨_, hLog⟩ := stepLog_coord_hasSum_of_vacuumLog C hX hEven hVac
  have hHistory : ordinary w g (j+1) w.L =
      logNormalized (partialWick C (expTrunc (substitute X))) := rfl
  rw [hHistory]
  apply (hLog u hu).sigma_of_hasSum _ hAbs.of_norm
  intro r
  have hSlice : nativeJetFamilyMass (fun p : FiniteWindowGroupedCutIndex r => (K ⟨r,p⟩).degree)
      T κ ρ R R (fun p => d ⟨r,p⟩) (fun p => ν ⟨r,p⟩) < ⊤ := by
    unfold nativeJetFamilyMass at hMass ⊢
    rw [ENNReal.tsum_sigma'] at hMass
    exact (ENNReal.le_tsum r).trans_lt hMass
  letI : IsEmpty (Σ _ : Fin (r+1), Fin 0) := ⟨fun p => p.2.elim0⟩
  let keep : Fin 0 ≃ Σ _ : Fin (r+1), Fin 0 := Equiv.equivOfIsEmpty _ _
  letI (i : Fin (r+1)) (v : SelectedScalarInputWord) :
      IsFiniteMeasure (U v.1.val 0 v.2 Fin.elim0).variation := hU v
  have hOrder := packet8_finiteWindowTransferOrder_hasSum_of_fullRows_and_mass w g j
    κ ρ R R hκ hρ hR (I := fun _ => SelectedScalarInputWord) (src := fun _ => 0)
    (fun _ v => v.1.val) (fun _ v => v.1.property.1) (fun _ v => Prod.fst ∘ v.2)
    (fun _ v => selectedPlaneDirections ∘ v.2)
    (fun _ v l => selectedPlaneDirections_length_le_two (v.2 l))
    (fun _ v => U v.1.val 0 v.2 Fin.elim0) keep Fin.elim0 u hu
    (fun x => (hNeutral x).trans (Fin.prod_univ_zero _).symm) (fun _ => X) (fun _ => hY)
  have hKeep : (⇑keep : Fin 0 → Σ _ : Fin (r+1), Fin 0) = Fin.elim0 := Subsingleton.elim _ _
  rw [stepLogCoefficient_eq_cumulant, map_smul, map_smul, smul_eq_mul]
  exact hOrder (by simpa only [hKeep, K, d, ν, finiteWindowGroupedOrdinaryCutAt,
    finiteWindowGroupedCut] using hSlice)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
