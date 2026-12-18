-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceActualRgFamilyLiftFirst
public import TiltedIsing.Impl.Transfer.InterfaceActualDiagonalFromRgLiftFirst
import TiltedIsing.Impl.RG.InterfaceSectorHeightCylinders
import TiltedIsing.Impl.RG.InterfaceSectorHeightIdentification
import TiltedIsing.External.Defs.PeriodicMatchingToPlane
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationTransport
import TiltedIsing.Impl.Transfer.InterfaceActualDiagonalFromRg

/-! # Sector transfer for the actual lift-first interface coefficients -/

public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open Dimers (periodicMatchingToPlane)
open scoped Classical ENNReal InterfaceDiscreteMeasurable

/-- The part of the interface RG input that identifies the signed completion
on the diagonal sector with the actual image mass (§6.5.1 [`sec:interface-rooting`]).
This is the fixed-temperature completion contract, specialized here
for integration with the prescribed-sector API. -/
@[expose] def InterfaceLiftFirstSectorSignedCompletionAt {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (F : RGAdmissible (ℝ × ℝ))
    (β θ₁ θ₂ : ℝ) : Prop :=
  ∀ (Θ : ℕ+ → ℕ+ × ℕ+), TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
    ∀ᶠ n : ℕ+ in atTop, ∀ (hn : 3 ≤ (n : ℕ)) (hd : (n, (Θ n).1, (Θ n).2) ∈ F.diagonalTori)
      (M : RootingVolumeTorusTiling n (Θ n).1 (Θ n).2),
      let T := coefficientRgSelectedDiagonalTorus F n (Θ n).1 (Θ n).2 hd
      let hT := coefficientRgSelectedDiagonalTorus_mem F n (Θ n).1 (Θ n).2 hd
      let hL := coefficientRgSelectedDiagonalTorus_lattice F n (Θ n).1 (Θ n).2 hd
      ENNReal.ofReal (rgTorusPatternCompletion (F.torusCoefficient β (θ₁, θ₂) T hT)
        (coefficientRgPhysicalSectorEquiv n (Θ n).1 (Θ n).2 hL M).1.1) =
          interfaceImageMass U β hn M

/-- The cofinal reindexing applies a diagonal sector limit to a
sequence that agrees with the sector laws eventually. The finite initial
indices can be replaced by one member torus without affecting the limit
(Theorem 5.1 [`thm:coefficient-rg`]; Theorem 5.44 [`thm:fixed-sector-limit`]). -/
private theorem liftFirstSectorLocalLimit_of_eventualDiagonal
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {θ₁ θ₂ : ℝ} (hξ : (θ₁, θ₂) ∈ F.parameterRange)
    (ν : StationaryErgodicLozengeLaw)
    (hlim : CoefficientRgPrescribedSectorLocalLimit F hβ θ₁ θ₂ hξ ν)
    (n Θ₁ Θ₂ : ℕ+ → ℕ+)
    (hn : Tendsto (fun k => (n k : ℕ)) atTop atTop)
    (hΘ : CoefficientRgWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (hdiag : ∀ᶠ k in atTop, (n k, Θ₁ k, Θ₂ k) ∈ F.diagonalTori)
    (P : ℕ+ → Measure (ℤ × ℤ → ℤ))
    (hP : ∀ᶠ k in atTop,
      ∀ (hd : (n k, Θ₁ k, Θ₂ k) ∈ F.diagonalTori)
        (hk : ∃ M : RGTorusPerfectEdgeMatching
            (coefficientRgSelectedDiagonalTorus F (n k) (Θ₁ k) (Θ₂ k) hd),
          rgTorusPerfectMatchingOrientationCounts M =
            coefficientRgDiagonalCounts (n k) (Θ₁ k) (Θ₂ k)),
        P k = coefficientRgSelectedDiagonalSectorHeightMeasure F hβ hξ
          (n k) (Θ₁ k) (Θ₂ k) hd hk) :
    TiltedIsing.ConvergesLocally P (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)) := by
  obtain ⟨a, ha⟩ := hdiag.exists
  let k' (k : ℕ+) := if (n k, Θ₁ k, Θ₂ k) ∈ F.diagonalTori then k else a
  have hmember (k) : (n (k' k), Θ₁ (k' k), Θ₂ (k' k)) ∈ F.diagonalTori := by
    by_cases hk : (n k, Θ₁ k, Θ₂ k) ∈ F.diagonalTori <;> simp [k', hk, ha]
  have hsame : ∀ᶠ k in atTop, k' k = k :=
    hdiag.mono fun _ hk => ite_eq_left hk
  have hcofinal : Tendsto k' atTop atTop := tendsto_id.congr' (hsame.mono fun _ hk => hk.symm)
  obtain ⟨hk, hl⟩ := hlim (n ∘ k') (Θ₁ ∘ k') (Θ₂ ∘ k') hmember (hn.comp hcofinal)
      ⟨hΘ.1.comp hcofinal, hΘ.2.comp hcofinal⟩
  intro A η
  apply (hl A η).congr'
  filter_upwards [hsame, hP] with k hsamek hPk
  have hreplace (j : ℕ+) (hj : j = k)
      (hd : (n j, Θ₁ j, Θ₂ j) ∈ F.diagonalTori)
      (hw : ∃ M : RGTorusPerfectEdgeMatching
          (coefficientRgSelectedDiagonalTorus F (n j) (Θ₁ j) (Θ₂ j) hd),
        rgTorusPerfectMatchingOrientationCounts M =
          coefficientRgDiagonalCounts (n j) (Θ₁ j) (Θ₂ j)) :
      P k = coefficientRgSelectedDiagonalSectorHeightMeasure F hβ hξ
        (n j) (Θ₁ j) (Θ₂ j) hd hw := by
    subst j
    exact hPk hd hw
  rw [hreplace (k' k) hsamek (hmember k) (hk k)]
  rfl

/-- The actual temperature slices identify the signed completion with the
image mass along every admissible winding (§6.5.1 [`sec:interface-rooting`]). -/
theorem interfaceActualTemperatureRgFamilyLiftFirst_signedCompletion {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    let F := interfaceActualTemperatureRgFamilyLiftFirst U K hK
    ∀ᶠ β : ℝ in atTop, ∀ (_ : β ∈ (F.slice β).betaRange) (θ₁ θ₂ : ℝ),
      InterfaceLiftFirstSectorSignedCompletionAt U (F.slice β) β θ₁ θ₂ := by
  dsimp only [interfaceActualTemperatureRgFamilyLiftFirst, TemperatureIndexedFamily.constant]
  filter_upwards [interfaceActualRgFamiliesLiftFirst_signedCompletion U K hK] with β hcomplete
  intro hβ θ₁ θ₂ Θ _
  exact Eventually.of_forall fun n hn hd M =>
    hcomplete hβ (θ₁, θ₂) n (Θ n).1 (Θ n).2 hn hd M

/-- Statement (§6.5.1 [`sec:interface-rooting`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
The selected diagonal coefficient law has the physical image mass at the
same temperature and prescribed limiting slope. The fixed-slope sector law
therefore gives the physical orientation cylinders along every admissible
winding sequence. -/
theorem interfaceActualRgFamiliesLiftFirst_sectorTransfer :
    InterfaceRgSectorTransferStatementLiftFirst interfaceActualRgFamiliesLiftFirst := by
  intro C₀ U K hK hbase
  let F := interfaceActualRgFamiliesLiftFirst U K hK
  obtain ⟨β₀, hcompletion⟩ :=
    eventually_atTop.mp (interfaceActualTemperatureRgFamilyLiftFirst_signedCompletion U K hK)
  refine ⟨β₀, fun β hlarge hβ θ₁ θ₂ hθ L _hmix hloc => ?_⟩
  apply interfaceSectorOrientationConvergence_of_imageMap
  intro Θ hΘ
  let lift (n : ℕ+) (M : RootingVolumeTorusTiling n (Θ n).1 (Θ n).2) :
      PlaneHoneycombMatching := periodicMatchingToPlane
        (physicalMatchingEquiv n (Θ n).1 (Θ n).2 M.1)
  let P (n : ℕ+) : Measure PlaneHoneycombMatching :=
    if hn : 3 ≤ (n : ℕ) then (interfaceImageMeasure U β hn).map (lift n) else L.measure
  let Q (n : ℕ+) : Measure ((ℤ × ℤ) → InterfaceJointLimitBase) :=
    (P n).map interfaceSectorOrientationField
  have hn3 : ∀ᶠ n : ℕ+ in atTop, 3 ≤ (n : ℕ) :=
    (eventually_ge_atTop (3 : ℕ+)).mono fun n hn => by exact_mod_cast hn
  have hnTop : Tendsto (fun n : ℕ+ => (n : ℕ)) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k.succPNat] with n hn
    exact (Nat.le_succ k).trans (show k + 1 ≤ (n : ℕ) from hn)
  have hheight : Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    (continuous_pi fun x => hmsosMatchingHeight_continuous x).measurable
  have hheightSector := liftFirstSectorLocalLimit_of_eventualDiagonal F hβ (hbase.slopes hθ) L
    hloc id (fun n => (Θ n).1) (fun n => (Θ n).2) hnTop hΘ
    (interfaceActualRgFamiliesLiftFirst_eventually_diagonal U K hK hθ Θ hΘ)
    (fun n => (P n).map matchingHeight)
  have hheightLimit : TiltedIsing.ConvergesLocally (fun n => (P n).map matchingHeight)
      (L.measure.map matchingHeight) := by
    rw [← show (hmsosDiagonalHeightLaw L : Measure (ℤ × ℤ → ℤ)) =
      L.measure.map matchingHeight from ProbabilityMeasure.toMeasure_map _]
    apply hheightSector
    filter_upwards [hn3, hcompletion β hlarge hβ θ₁ θ₂ Θ hΘ] with n hn hcomp
    intro hd hk
    simp only [P, dite_eq_left hn]
    rw [Measure.map_map hheight measurable_from_top]
    exact (interfaceSectorHeightMeasure_eq_of_completion U F hβ (hbase.slopes hθ) hn _ _ _ hk
      (hcomp hn hd)).symm
  refine ⟨Q, Eventually.of_forall fun n hn => ?_, ?_⟩
  · simp only [Q, P, dite_eq_left hn]
    rw [Measure.map_map measurable_interfaceSectorOrientationField measurable_from_top]
    rfl
  · exact interfaceSectorOrientation_baseConvergence_of_heightCylinders P L.measure hheightLimit

end TiltedIsing.Impl.Transfer
