-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeSectorRead
public import TiltedIsing.Impl.RG.DensityTransferNativeBranchRead
public import TiltedIsing.Impl.RG.DensityTransferNativeContactAmplitudes
import Mathlib.Tactic

/-! # The moving marked shell read on its native coefficients -/

public section

open MeasureTheory PowerSeries
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The actual moving coefficient rows read the whole native shell
when the incoming masked readouts, weighted coefficient bounds and
absolute contact amplitudes are supplied. -/
theorem selectedNativeTransferShell_hasSum_of_incomingMasses_and_contactAmplitudes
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
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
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
    let S := ((2 : ℝ)^j)⁻¹
    let hS : 0 < S := inv_pos.mpr (pow_pos zero_lt_two _)
    let geom := nativePositionTrimGeometryT T S hS
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let d := (nativeDivisor D g j)⁻¹
    let carry (v : I 1) := d^(labels.degree 1 v/2) • U 1 v
    let K (r : ℕ) (p : NativePositionShellTuple I 1 r) :=
      NativePositionRetainedSubset (fun k => labels.degree _ (p k)) (fun k => labels.colors _ (p k))
    let Wick (r : ℕ) (p : NativePositionShellTuple I 1 r) := {k : K r p // 0 < k.pairs}
    let raw (r : ℕ) (p : NativePositionShellTuple I 1 r) (k : K r p) :=
      k.coefficient (nativePositionShellGeometryT D g j L) 0 (fun k => labels.directions _ (p k))
        nativePositionTupleSource (fun k => U _ (p k))
        (fun k => if nativePositionTupleSector 1 k = 0 then 1 else d) 1
    let ampC (v : I 1) := nativePositionContactAmplitude (nativePositionCarryTrim labels v) geom
      (labels.colors 1 v) 1 (carry v)
    let trim r p (k : Wick r p) :=
      k.val.trim (fun i => labels.directions _ (p i)) (nativePositionSourceDegree_le 1)
    let ampW r p (k : Wick r p) :=
      nativePositionContactAmplitude (trim r p k) geom k.val.colors 1 (raw r p k.val)
    let tested r p (k : K r p) := read (finiteWindowTransferWord w k.colors
      (k.directions (fun l => labels.directions _ (p l))) (fun _ => n) (raw r p k))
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
    (∀ v, (∫⁻ y, referenceUV_torusSteinerWeight (S*T) κ (S • y) ∂(carry v).variation) < ⊤) →
    (∀ r p (k : Wick r p),
      (∫⁻ y, referenceUV_torusSteinerWeight (S*T) κ (S • y) ∂(raw r p k.val).variation) < ⊤ ∧
        IsFiniteMeasure (raw r p k.val).variation) →
    (∀ l, Summable fun v => ampC v l) →
    (∀ l r, Summable fun p => ∑' k, ampW r p k l) →
    (∀ l, Summable fun r => ∑' p, ∑' k, ampW r p k l) →
    HasSum F (read (nativeReceivingTransfer D g L j x)) := by
  classical
  intro D c T w read Q C V A Y S hS geom a d carry K Wick raw ampC trim ampW tested R new rows
    F car wick cum x hx hConserve hMask hRows hUV hIR hVac hOut hCarry hRaw hAmpC hAmpW hAmpOrders
  have hConserve' z : (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ _l : Fin 1, finiteWindowTransferCharacter T z n := by
    rw [Fin.prod_univ_one]
    exact hConserve z
  let cC v := (nativePositionCarryTrim labels v).contactReadT c L T S hS a (labels.colors 1 v)
    read (carry v)
  let wC r p := ∑ k : Wick r p, (trim r p k).contactReadT c L T S hS a k.val.colors
    read (raw r p k.val)
  obtain ⟨hcC, hwC, hwOrders, hAtom⟩ := nativePositionShellTaylorContactReads_summable_and_sum
    labels w g j U n u hConserve' hAmpC hAmpW hAmpOrders
  have hWick r (p : NativePositionShellTuple I 1 r) :
      wick r p = (∑ k : Wick r p, tested r p k.val) - wC r p :=
    nativePositionShellRowsT_movingWick_sum_coord labels w g j κ hκ
      r U p n u hConserve' (fun k hk => (hRaw r p ⟨k,hk⟩).1) (fun k hk => (hRaw r p ⟨k,hk⟩).2)
  have hSplit r (p : NativePositionShellTuple I 1 r) :
      cum r p = (∑ k : Wick r p, tested r p k.val) +
        ∑ k : {k : K r p // ¬0 < k.pairs}, tested r p k.val :=
    (Fintype.sum_subtype_add_sum_subtype (fun k : K r p => 0 < k.pairs) (tested r p)).symm
  refine selectedNativeTransferShell_hasSum_of_signedBranches P i g j hz hL labels U hDirs κ ρ hκ.le hρ
    n u hu x hx hConserve hMask hRows hUV hIR hVac hOut wC cC hcC hwC hwOrders ?_ ?_ hAtom
  · intro p
    let f k := labels.degree _ (p k)
    let β k := labels.colors _ (p k)
    let full := nativePositionFullRetainedSubset (fun k => labels.even _ (p k))
      (fun k => labels.positive _ (p k)) β
    have hFull : full.pairs = 0 := nativePositionFullRetainedSubset_pairs _ _ _
    let uncontracted : {k : K 0 p // ¬0 < k.pairs} := ⟨full, by simp [hFull]⟩
    let incoming := d^(labels.degree 1 (p 0)/2) * read (Y 1 (p 0))
    have hReadFull : tested 0 p full = incoming :=
      selectedNativeTransferFullRootSubset_divided_coord_eq_input P i g j hz hL labels U p
        (fun k => hDirs _ (p k)) full hFull n u hConserve'
    have hOnly : (∑ k : {k : K 0 p // ¬0 < k.pairs}, tested 0 p k.val) = incoming := by
      rw [Fintype.sum_eq_single uncontracted]
      · exact hReadFull
      · intro k hk
        exfalso
        apply hk
        apply Subtype.ext
        exact NativePositionRetainedSubset.eq_of_slots_eq (funext fun l =>
          k.val.slots_eq_univ_of_pairs_eq_zero (Nat.eq_zero_of_not_pos k.property) l)
    have hCar : car (p 0) = incoming - cC (p 0) := by
      let : IsFiniteMeasure (U 1 (p 0)).variation :=
        (‹∀ m v, IsFiniteMeasure (U m v).variation›) 1 (p 0)
      dsimp only [car]
      rw [tsum_fintype]
      exact nativePositionShellRowsT_movingCarry_coord labels w g j κ hκ
        U (p 0) n u hConserve' (hCarry _)
    change car (p 0) + wick 0 p = cum 0 p - cC (p 0) - wC 0 p
    rw [hCar, hWick, hSplit, hOnly]
    ring
  · intro r p
    have hNone : (∑ k : {k : K (r+1) p // ¬0 < k.pairs}, tested (r+1) p k.val) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      exact nativeTransferRootedSubset_coord_eq_zero_of_pairs_lt labels w g j (r+1) U p k.val
        ((Nat.eq_zero_of_not_pos k.property).symm ▸ Nat.succ_pos r) n u
    change wick (r+1) p = cum (r+1) p - wC (r+1) p
    rw [hWick, hSplit, hNone, add_zero]

/-- On the ordinary activity range, the moving shell test only needs
the incoming representations and their mass caps, the vacuum guards,
and a finite outgoing raw mass. -/
theorem selectedNativeTransferShell_hasSum_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    (L : ℝ) (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    (κ ρ a₀ A₀ : ℝ), 0 < κ → κ ≤ κ₀ → 0 < ρ → 0 < a₀ → 0 < A₀ →
    a₀ + A₀/4 ≤ A₀ → Γ ≤ (A₀/4)^2 → a₀ + 4 * Real.sqrt Γ ≤ A₀ →
    ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : NativePositionWords labels),
    (∀ m v l, (labels.directions m v l).length ≤ 2) →
    ∀ (n : ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L))),
    u.Nonempty →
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
    let S := ((2 : ℝ)^j)⁻¹
    let spatial (m : Fin 2) (v : I m)
        (μ : VectorMeasure ((Fin (labels.degree m v) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
      ∫⁻ y, referenceUV_torusSteinerWeight (S*T) κ (S • y) ∂μ.variation
    let price (m : Fin 2) (v : I m) :=
      let d : ℂ := if m = 0 then 1 else (nativeDivisor D g j)⁻¹
      nativeJetMass T κ A₀ S S (labels.directions m v) (d^(labels.degree m v/2) • U m v)
    let R := ((2 : ℝ)^j)⁻¹/2
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsT_withContacts labels D g j L U
    let F (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      read (finiteWindowTransferWord w (new.colors 1 l) (new.directions 1 l) (fun _ => n) (rows 1 l))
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
    (∀ m v, spatial m v (U m v) < ⊤) →
    (∀ m, (∑' v, price m v) < ⊤) →
    ENNReal.ofReal θ * (∑' v, price 0 v) ≤ 1/2 →
    HasSum F (read (nativeReceivingTransfer D g L j x)) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hAmp⟩ := selectedNativeTransferContactAmplitudes_of_activity P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j hz L hL _ _ _ κ ρ a₀ A₀ hκ hCap hρ ha₀ hA₀ hUnary hGram hConnected
    I labels U hDirs n u hu D c T w read Q C V A Y S spatial price R new rows F x hx hConserve hMask
    hRows hUV hIR hVac hOut hSpatial hPrice hSmall
  have hFinite (m : Fin 2) (v : I m) : IsFiniteMeasure (U m v).variation := by
    let : Nonempty (Fin (labels.degree m v) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m v⟩⟩
    constructor
    rw [← lintegral_one]
    have hWeight (y : (Fin (labels.degree m v) ⊕ Fin m.val) → ℝ × ℝ) :
        1 ≤ referenceUV_torusSteinerWeight (S*T) κ (S • y) :=
      referenceUV_torusSteinerWeight_one_le (S*T) κ hκ.le _
    exact (lintegral_mono (μ := (U m v).variation) hWeight).trans_lt (hSpatial m v)
  obtain ⟨hRaw, hCarry, hTuples, hOrders⟩ :=
    hAmp i g j hz hL κ hκ hCap labels U a₀ A₀ ha₀ hA₀ hUnary hGram hConnected hDirs
      hSpatial hPrice hSmall 1
  refine selectedNativeTransferShell_hasSum_of_incomingMasses_and_contactAmplitudes
    P i g j hz hL labels U hDirs κ ρ hκ hρ n u hu x hx hConserve hMask hRows hUV hIR hVac hOut
    ?_ (fun r p k => ⟨(hRaw r p k.val).2, (hRaw r p k.val).1⟩) hCarry hTuples hOrders
  intro v
  rw [VectorMeasure.variation_smul, lintegral_smul_measure]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hSpatial 1 v)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
