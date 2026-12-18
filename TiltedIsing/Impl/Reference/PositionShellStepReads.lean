-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionSourceLogReadout
public import TiltedIsing.Impl.Reference.PositionMaskedReads
public import TiltedIsing.Impl.Reference.PositionWordSupport
public import TiltedIsing.Impl.Reference.PositionTargetSupport
public import TiltedIsing.Impl.Reference.RecursiveLatticePrefix
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import Mathlib.Tactic

/-! # The receiving readout of the torus shell rows at the next depth

The masked coordinates of both sectors of the native torus shell rows
were identified with the native targets on translation-neutral sets of
positive size. On every other set both the restored words and the
targets vanish. Together these give the receiving-row identity at depth
`j+1` under every linear test invariant under the outgoing projection,
which is the form required by `Packet7R1LatticeReceivingRows`. -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- **Outgoing reads from supported coordinates.** If the rows and the
target vanish on the empty set, on every set containing a
fluctuation-block generator and on every set with a nontrivial retained
translation character, and the incoming-masked rows read out to the
target on every remaining incoming-invariant coordinate, then the rows
have the outgoing receiving readout of the target under every
outgoing-invariant linear test. -/
theorem hasSum_succMaskedRead_of_supportedCoordinates
    {ι : Type*} (c L T : ℝ) (hc : 0 < c) (j : ℕ) (rows : ι → Alg (irDim c L))
    (X : Alg (irDim c L))
    (hRows : ∀ l (u : Finset (Fin (4*irDim c L))), (u = ∅ ∨ (¬ ∀ k ∈ u, InPhiBlock k) ∨
      ¬ ∀ z, (∏ k ∈ u, nativeCenteredRetainedTranslation c L T z k) = 1) →
      (basis _).coord u (rows l) = 0)
    (hX : ∀ u : Finset (Fin (4*irDim c L)), (u = ∅ ∨ (¬ ∀ k ∈ u, InPhiBlock k) ∨
      ¬ ∀ z, (∏ k ∈ u, nativeCenteredRetainedTranslation c L T z k) = 1) →
      (basis _).coord u X = 0)
    (hMain : ∀ u : Finset (Fin (4*irDim c L)), (basis _).coord u 1 = 0 →
      (∀ z, (∏ k ∈ u, nativeCenteredRetainedTranslation c L T z k) = 1) →
      (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection c L j Z) = (basis _).coord u Z) →
      HasSum (fun l => (basis _).coord u (nativeReceivingLowModeProjection c L j (rows l)))
        ((basis _).coord u X)) :
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      (∀ Z, read (nativeReceivingLowModeProjection c L (j+1) Z) = read Z) →
      HasSum (fun l => read (rows l)) (read (nativeReceivingLowModeProjection c L (j+1) X)) := by
  classical
  refine hasSum_maskedRead_of_maskedCoordinates c L (j+1) rows X fun u hu => ?_
  have hQj (Z : Alg (irDim c L)) :
      (basis _).coord u (nativeReceivingLowModeProjection c L j Z) = (basis _).coord u Z := by
    rw [← hu, nativeReceivingLowModeProjection_succ_apply c L hc j Z, hu]
  by_cases hS : u = ∅ ∨ (¬ ∀ k ∈ u, InPhiBlock k) ∨
      ¬ ∀ z, (∏ k ∈ u, nativeCenteredRetainedTranslation c L T z k) = 1
  · simp only [hRows _ u hS, hX u hS]
    exact hasSum_zero
  · push Not at hS
    obtain ⟨hne, -, hNeutral⟩ := hS
    have h1 : (basis _).coord u 1 = 0 := by
      rw [← basis_empty, coord_basis]
      exact ite_eq_right_iff.mpr fun h => absurd h.symm hne.ne_empty
    have h := hMain u h1 hNeutral hQj
    simpa only [hQj] using h

/-- **The receiving rows of the torus shell at the next depth.** On the
activity range of the incoming sector masses, for outgoing rows of finite
mass in both sectors, on the guarded native run with summable scalar
logarithm and a disc of couplings, when the incoming ordinary and source
words reconstruct the depth-`j` shell input and source potential on the
incoming receiving mask, the outgoing rows of each sector have the
receiving readout of the depth-`(j+1)` shell input, resp. source
potential, under every linear test invariant under the outgoing
projection. -/
theorem selectedPositionTorusShellRows_succ_maskedReads
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ), ‖g‖ < δ →
      let D := packet7C3SelectedChart M i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))] (κ : ℝ),
        0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (a₀ A : ℝ), 0 < a₀ → 0 < A → a₀ + A/4 ≤ A →
      Γ ≤ (A/4)^2 → a₀ + 4 * Real.sqrt Γ ≤ A →
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      let T := c/2*L
      let spatial (n : Fin 2) (i : I n)
          (Y : MeasureTheory.VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂Y.variation
      (∀ n i, spatial n i (U n i) < ⊤) →
      let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let price (n : Fin 2) (i : I n)
          (Y : MeasureTheory.VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        nativeJetMass T κ A R R (labels.directions n i) (d n ^ (labels.degree n i/2) • Y)
      (∀ n, (∑' i, price n i (U n i)) < ⊤) →
      ENNReal.ofReal θ * (∑' i, price 0 i (U 0 i)) ≤ 1/2 →
      ∀ (ρ : ℝ), 0 < ρ →
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionShellRowsT_withContacts labels D g j L U
      nativeJetFamilyMass (new.degree 0) T κ ρ (R/2) (R/2) (new.directions 0) (rows 0) < ⊤ →
      nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1) (rows 1) < ⊤ →
      let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
      let X := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
      let S := gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile c
        packet7Gaussian g w w
      let Q := nativeReceivingLowModeProjection c L j
      let b := basis (irDim c L)
      let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L T a
        (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
      let Z := fun i : I 1 => nativeSuccessorPairedJetWord c L T a
        (labels.colors 1 i) (labels.directions 1 i) (U 1 i)
      1 ≤ T →
      (∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j + 1, nativeReceivingVacuum D g L k ≠ 0) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute X) n)‖) →
      (∀ v, Summable fun i => ‖b.coord v (Q (Y i))‖) →
      (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q X))) →
      (∀ v, Summable fun i => ‖b.coord v (Q (Z i))‖) →
      (∀ v, HasSum (fun i => b.coord v (Q (Z i))) (b.coord v (Q (S j L)))) →
      let Q' := nativeReceivingLowModeProjection c L (j+1)
      let X' := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g (j+1))
        (V (j+1) L)
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q' Z) = read Z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a (new.colors 0 l)
          (new.directions 0 l) (rows 0 l))) (read (Q' X'))) ∧
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q' Z) = read Z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a (new.colors 1 l)
          (new.directions 1 l) (rows 1 l))) (read (Q' (S (j+1) L)))) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hSector⟩ := selectedPositionTorusShellRows_maskedRead_hasSum.{0} M
  obtain ⟨δ, hδ, hTr⟩ := selectedNativeTargets_coord_eq_zero_of_nonneutral M
  refine ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, ?_⟩
  intro i g w j hg D c R a hz L hL _ _ _ κ hκ hcap I labels U a₀ A ha₀ hA hRes hGram hRes' hDirs
    T spatial hU d price hE hSmall ρ hρ new rows hOut0 hOut1 V X S Q b Y Z hSide hUV hIRs hVac
    hYs hY hZs hZ Q' X'
  have hc : 0 < c := packet7Radius_pos D
  have hR : 0 < R := by positivity
  have hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0 := fun k hk => hIRs k (by omega)
  have hVacj : nativeReceivingVacuum D g L j ≠ 0 := hIRs j (by omega)
  have hFinite (m : Fin 2)
      (hOut : nativeJetFamilyMass (new.degree m) T κ ρ (R/2) (R/2) (new.directions m)
        (rows m) < ⊤) (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) m) :
      MeasureTheory.IsFiniteMeasure (rows m l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ (R/2) (R/2) hκ.le hρ (half_pos hR)
      (new.positive m l) (new.directions m l) (rows m l) ((ENNReal.le_tsum l).trans_lt hOut)
  have hTrD := hTr i g hg L hL hSide T
  have hWords (m : Fin 2)
      (hOut : nativeJetFamilyMass (new.degree m) T κ ρ (R/2) (R/2) (new.directions m)
        (rows m) < ⊤) (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) m)
      (u : Finset (Fin (4*irDim c L))) (hu : u = ∅ ∨ (¬ ∀ k ∈ u, InPhiBlock k) ∨
        ¬ ∀ z, (∏ k ∈ u, nativeCenteredRetainedTranslation c L T z k) = 1) :
      b.coord u (nativeSuccessorPairedJetWord c L T a (new.colors m l) (new.directions m l)
        (rows m l)) = 0 := by
    have := hFinite m hOut l
    exact nativeSuccessorPairedJetWord_coord_eq_zero_of_unsupported c L T a u (new.even m l)
      (new.positive m l) _ _ _ hu
  refine ⟨?_, ?_⟩
  · refine hasSum_succMaskedRead_of_supportedCoordinates c L T hc j _ X' (hWords 0 hOut0) ?_ ?_
    · rintro u (rfl | hPhi | hN)
      · exact scalarPart_gmt20NativeShellInput_succ D g _ L j hVacj
      · exact coord_gmt20NativeShellInput_succ_eq_zero_of_not_all_phi D g _ L j u hPhi
      · by_cases hPhi : ∀ k ∈ u, InPhiBlock k
        · exact (hTrD u hPhi hN).1 (j+1) _
        · exact coord_gmt20NativeShellInput_succ_eq_zero_of_not_all_phi D g _ L j u hPhi
    · intro u hRead1 hNeutral hMask
      obtain ⟨-, hHas⟩ := hSector i g j hz hL κ hκ hcap labels U a₀ A ha₀ hA hRes hGram hRes'
        hDirs hU hE hSmall 0 ρ hρ hOut0 u hRead1 hNeutral hMask
      have hu : u.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        rw [← basis_empty, coord_basis] at hRead1
        simp at hRead1
      obtain ⟨-, hSeries⟩ := nativePositionOrdinaryCumulantSeries_eq_shellInput labels D g j L U
        hUV hIR hVac hYs hY u hu hMask
      have hKin := nativePositionKineticAtoms_coord_eq D g j hL u hNeutral
      simp only [ite_true] at hHas
      convert hHas using 1
      rw [← hSeries, hKin]
  · refine hasSum_succMaskedRead_of_supportedCoordinates c L T hc j _ (S (j+1) L)
      (hWords 1 hOut1) ?_ ?_
    · rintro u (rfl | hPhi | hN)
      · exact scalarPart_gmt20NativeSourcePotential_succ _ _ _ _ g w w j L
      · exact coord_gmt20NativeSourcePotential_succ_eq_zero_of_not_all_phi _ _ _ _ g w w j L u hPhi
      · by_cases hPhi : ∀ k ∈ u, InPhiBlock k
        · exact (hTrD u hPhi hN).2 w w (j+1)
        · exact coord_gmt20NativeSourcePotential_succ_eq_zero_of_not_all_phi _ _ _ _ g w w j L u
            hPhi
    · intro u hRead1 hNeutral hMask
      obtain ⟨-, hHas⟩ := hSector i g j hz hL κ hκ hcap labels U a₀ A ha₀ hA hRes hGram hRes'
        hDirs hU hE hSmall 1 ρ hρ hOut1 u hRead1 hNeutral hMask
      have hu : u.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        rw [← basis_empty, coord_basis] at hRead1
        simp at hRead1
      have hSucc := nativeSourceSuccessor_coord_hasSum_of_vacuumLog D g w L j hUV hIR hVac u hu
      have hOrd (r : ℕ) := (nativePositionSourceCumulantRead_hasSum labels D g w j L U r hYs hY
        hZs hZ (b.coord u) hMask).tsum_eq
      convert hHas using 1
      rw [Finset.sum_eq_zero fun l _ => by
        rw [show nativePositionKineticContacts _ g (j+1) 1 l = 0 from rfl, mul_zero], sub_zero]
      simp only [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), inv_one, one_pow, one_mul]
      exact hSucc.tsum_eq.symm.trans (tsum_congr fun r => (hOrd r).symm)

/-- **Recursive tracks under a joint invariant.** The receiving-row step
of the torus shell needs size bounds on the incoming family, so the
induction carries the readout identity together with the bounds. This
is `packet7R1RecursiveReceivingRows_of_seed_and_step` for an arbitrary
invariant. -/
theorem nativeJetRecursiveTrack_invariant_of_seed_and_step {Pair : ℕ → ℝ → Type*}
    (Inv : ∀ j, (∀ L, Pair j L) → Prop) (guard : ℕ → Prop)
    (seed : ∀ L, Pair 0 L) (shell : ∀ (j : ℕ) (L : ℝ), Pair j L → Pair (j+1) L)
    (hSeed : guard 0 → Inv 0 seed)
    (hStep : ∀ j U, (∀ k ≤ j+1, guard k) → Inv j U → Inv (j+1) (fun L => shell j L (U L))) :
    ∀ j, (∀ k ≤ j, guard k) → Inv j (nativeJetRecursiveTrack seed shell j) := by
  intro j
  induction j with
  | zero => exact fun h => hSeed (h 0 le_rfl)
  | succ j ih =>
    intro hGuard
    exact hStep j _ hGuard (ih fun k hk => hGuard k (Nat.le_trans hk (Nat.le_succ j)))

/-- **Masked coordinates from masked reads.** The receiving readout under
every invariant linear test gives the coordinatewise readout of the
projected rows, which is the incoming hypothesis of the next step. -/
theorem hasSum_maskedCoord_of_maskedReads
    {ι : Type*} (c L : ℝ) (j : ℕ) (rows : ι → Alg (irDim c L)) (X : Alg (irDim c L))
    (h : ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      (∀ Z, read (nativeReceivingLowModeProjection c L j Z) = read Z) →
      HasSum (fun l => read (rows l)) (read (nativeReceivingLowModeProjection c L j X)))
    (v : Finset (Fin (4*irDim c L))) :
    HasSum (fun l => (basis _).coord v (nativeReceivingLowModeProjection c L j (rows l)))
      ((basis _).coord v (nativeReceivingLowModeProjection c L j X)) := by
  obtain ⟨μ, hμ, hcoord⟩ := coord_receivingProjection c L j v
  have hIdem (Z : Alg (irDim c L)) : (basis _).coord v (nativeReceivingLowModeProjection c L j
      (nativeReceivingLowModeProjection c L j Z)) =
      (basis _).coord v (nativeReceivingLowModeProjection c L j Z) := by
    simp only [hcoord, ← mul_assoc]
    rcases hμ with rfl | rfl <;> simp
  have h' := h ((basis _).coord v ∘ₗ (nativeReceivingLowModeProjection c L j).toLinearMap)
    fun Z => by simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, hIdem]
  simpa only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, hIdem] using h'

end TiltedIsing.Impl.Reference.Packet7R1
