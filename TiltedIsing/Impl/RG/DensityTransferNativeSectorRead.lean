-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeOrderRead
public import TiltedIsing.Impl.RG.DensityTransferCenteredRows
public import TiltedIsing.Impl.RG.DensityTransferNativeContactSeries
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import all TiltedIsing.Impl.Reference.PositionShellSectorReadout

/-! # Signed recombination of a moving marked sector -/

public section

open MeasureTheory PowerSeries
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The shell-label sum restores the contacts removed from the carried
and Wick rows. The signed identities must hold on the actual outgoing
coefficient family, including the proper unary term at order zero. -/
theorem nativePositionShellRowsT_transfer_hasSum_of_sectorReads
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (window : Window)
    (g : ℂ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius window.D / 2) * window.L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius window.D / 2) * window.L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius window.D / 2) * window.L))]
    (U : NativePositionWords labels) (n : ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius window.D) window.L))) (hu : u.Nonempty)
    (cum wickContact : ∀ r, NativePositionShellTuple I 1 r → ℂ) (carryContact : I 1 → ℂ)
    (x : Alg (irDim (packet7InitialRadius window.D) window.L)) :
    let D := window.D
    let L := window.L
    let T := packet7InitialRadius D / 2 * L
    let R := ((2 : ℝ)^j)⁻¹/2
    let read := (basis _).coord u
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsT_withContacts labels D g j L U
    let F (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      read (finiteWindowTransferWord window (new.colors 1 l) (new.directions 1 l) (fun _ => n) (rows 1 l))
    let car (i : I 1) := ∑' b, F (.carry i b)
    let wick (r : ℕ) (p : NativePositionShellTuple I 1 r) :=
      ∑' l : NativePositionWickBranch labels 1 p, F (.wick r p l.1.val l.1.property l.2)
    (∀ l v, (new.directions 1 l v).length ≤ 2) →
    nativeJetFamilyMass (new.degree 1) T κ ρ R R (new.directions 1) (rows 1) < ⊤ →
    Summable carryContact →
    (∀ r, Summable (wickContact r)) →
    (Summable fun r => ∑' p, wickContact r p) →
    (∀ p, car (p 0) + wick 0 p = cum 0 p - carryContact (p 0) - wickContact 0 p) →
    (∀ r p, wick (r+1) p = cum (r+1) p - wickContact (r+1) p) →
    (∑ l : NativePositionLocalLabel 1, F (.contact l)) =
      (∑' i, carryContact i) + (∑' r, ∑' p, wickContact r p) →
    HasSum (fun r => ∑' p, cum r p) (read (nativeReceivingTransfer D g L j x)) →
    HasSum F (read (nativeReceivingTransfer D g L j x)) := by
  classical
  intro D L T R read new rows F car wick hDirs hOut hCarryContact hWickContact hContacts
    hZero hPos hAtom hCum
  have hR : 0 < R := half_pos (inv_pos.mpr (pow_pos zero_lt_two _))
  let finiteRow (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :
      IsFiniteMeasure (rows 1 l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ hR
      (new.positive 1 l) (new.directions 1 l) (rows 1 l)
      ((ENNReal.le_tsum l).trans_lt hOut)
  obtain ⟨E, hE, hBound⟩ := finiteWindowTransferWord_coord_envelope_of_mass window
    (new.degree 1) κ ρ R R hκ hρ hR u hu (new.colors 1) (new.directions 1) hDirs (rows 1) hOut
  have hF : Summable F := Summable.of_norm
    (tsum_enorm_ne_top_iff_summable_norm.mp ((ENNReal.tsum_le_tsum (hBound (fun _ => n))).trans_lt hE).ne)
  let e := sectorShellLabelEquiv labels (C := NativePositionLocalLabel) 1
  have hSplit : Summable (F ∘ e) := e.summable_iff.mpr hF
  have hCar := hSplit.comp_injective Sum.inl_injective
  have hRest := hSplit.comp_injective Sum.inr_injective
  have hWick := hRest.comp_injective Sum.inl_injective
  have hAtomSum := hRest.comp_injective Sum.inr_injective
  have hWickEq r :
      (∑' y : Σ p : NativePositionShellTuple I 1 r, NativePositionWickBranch labels 1 p,
          F (.wick r y.1 y.2.1.val y.2.1.property y.2.2)) = ∑' p, wick r p :=
    (hWick.sigma_factor r).tsum_sigma
  have hWickOrders : Summable fun r => ∑' p, wick r p :=
    hWick.sigma.congr hWickEq
  let root := (Equiv.prodUnique (I 1) (Fin 0 → I 0)).symm.trans
    (nativePositionRootedTupleEquiv (I := I) 1 0)
  obtain ⟨_, _, hTotal⟩ := sector_tsum_eq_of_rowIdentities root car wick cum wickContact
    carryContact (∑ l, F (.contact l)) 0 hCar.sigma (fun r => (hWick.sigma_factor r).sigma)
    hWickOrders hCarryContact hWickContact hContacts hZero hPos (by simpa only [sub_zero] using hAtom)
  have hCarTotal : (∑' l, ((F ∘ e) ∘ Sum.inl) l) = ∑' i, car i := hCar.tsum_sigma
  have hWickTotal : (∑' l, (((F ∘ e) ∘ Sum.inr) ∘ Sum.inl) l) =
      ∑' r, ∑' p, wick r p := hWick.tsum_sigma.trans (tsum_congr hWickEq)
  have hAtomTotal : (∑' l, (((F ∘ e) ∘ Sum.inr) ∘ Sum.inr) l) = ∑ l, F (.contact l) :=
    tsum_fintype _
  have hSum : (∑' l, F l) = (∑' i, car i) + (∑' r, ∑' p, wick r p) + ∑ l, F (.contact l) := by
    calc
      (∑' l, F l) = ∑' l, (F ∘ e) l := (e.tsum_eq F).symm
      _ = (∑' l, ((F ∘ e) ∘ Sum.inl) l) + ∑' l, ((F ∘ e) ∘ Sum.inr) l :=
        Summable.tsum_sum hCar hRest
      _ = (∑' i, car i) + ((∑' r, ∑' p, wick r p) + ∑ l, F (.contact l)) := by
        rw [hCarTotal, Summable.tsum_sum hWick hAtomSum]
        exact congrArg (fun z => (∑' i, car i) + z) (congrArg₂ (· + ·) hWickTotal hAtomTotal)
      _ = _ := (add_assoc _ _ _).symm
  have hHas := hF.hasSum
  rw [hSum, hTotal, sub_zero, hCum.tsum_eq] at hHas
  exact hHas

/-- On a conserving receiving coordinate, the signed Taylor branch
identities identify the complete shell sum with the native transfer
on the same moving marked input. -/
theorem selectedNativeTransferShell_hasSum_of_signedBranches
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    [∀ m v, IsFiniteMeasure (U m v).variation]
    (hDirs : ∀ m v l, (labels.directions m v l).length ≤ 2)
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (n : ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L)))
    (hu : u.Nonempty) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let w : Window := ⟨D, L, hL, 0⟩
    let read := (basis _).coord u
    let Q := nativeReceivingLowModeProjection c L j
    let C := nativeReceivingCovariance D g L j
    let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
    let Y (m : Fin 2) (v : I m) :=
      finiteWindowTransferWord w (labels.colors m v) (labels.directions m v) (fun _ => n) (U m v)
    let tested (r : ℕ) (p : NativePositionShellTuple I 1 r)
        (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k)) (fun k => labels.colors _ (p k))) :=
      let dirs k := labels.directions _ (p k)
      let d k : ℂ := if nativePositionTupleSector 1 k = 0 then 1 else (nativeDivisor D g j)⁻¹
      let ν := K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs nativePositionTupleSource
        (fun k => U _ (p k)) d 1
      read (finiteWindowTransferWord w K.colors (K.directions dirs) (fun _ => n) ν)
    let R := ((2 : ℝ)^j)⁻¹/2
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsT_withContacts labels D g j L U
    let F (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      read (finiteWindowTransferWord w (new.colors 1 l) (new.directions 1 l) (fun _ => n) (rows 1 l))
    let car (v : I 1) := ∑' b, F (.carry v b)
    let wick (r : ℕ) (p : NativePositionShellTuple I 1 r) :=
      ∑' l : NativePositionWickBranch labels 1 p, F (.wick r p l.1.val l.1.property l.2)
    let cum (r : ℕ) (p : NativePositionShellTuple I 1 r) := ∑ K, tested r p K
    ∀ (x : Alg (irDim c L)), parityMap _ x = x →
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      finiteWindowTransferCharacter T z n) →
    (∀ Z, read (Q Z) = read Z) →
    (∀ m v, HasSum (fun l => (basis _).coord v (Q (Y m l)))
      ((basis _).coord v (Q (if m = 0 then A else x)))) →
    (∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
    (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
    Summable (fun t => ‖scalarPart (stepLogCoefficient C (substitute A) t)‖) →
    nativeJetFamilyMass (new.degree 1) T κ ρ R R (new.directions 1) (rows 1) < ⊤ →
    ∀ (wickContact : ∀ r, NativePositionShellTuple I 1 r → ℂ) (carryContact : I 1 → ℂ),
    Summable carryContact →
    (∀ r, Summable (wickContact r)) →
    (Summable fun r => ∑' p, wickContact r p) →
    (∀ p, car (p 0) + wick 0 p = cum 0 p - carryContact (p 0) - wickContact 0 p) →
    (∀ r p, wick (r+1) p = cum (r+1) p - wickContact (r+1) p) →
    (∑ l : NativePositionLocalLabel 1, F (.contact l)) =
      (∑' v, carryContact v) + (∑' r, ∑' p, wickContact r p) →
    HasSum F (read (nativeReceivingTransfer D g L j x)) := by
  intro D c T w read Q C V A Y tested R new rows F car wick cum x hx hConserve hMask hRows
    hUV hIR hVac hOut wickContact carryContact hCarryContact hWickContact hContacts hZero hPos hAtom
  exact nativePositionShellRowsT_transfer_hasSum_of_sectorReads labels w g j κ ρ hκ hρ U n u hu
    cum wickContact carryContact x
    (nativePositionShellWordLabels_directions_length_le_two labels nativePositionLocalWordLabels
      hDirs nativePositionLocalWordLabels_directions_length_le_two 1)
    hOut hCarryContact hWickContact hContacts hZero hPos hAtom
    (selectedNativeTransferRootedSeries_hasSum P i g j hz hL labels U hDirs n u hu x hx
      hConserve hMask hRows hUV hIR hVac)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
