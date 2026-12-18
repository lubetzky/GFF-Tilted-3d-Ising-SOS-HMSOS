-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedCoord
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryTrimRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
import TiltedIsing.Impl.RG.DressedReferenceParity
import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import all TiltedIsing.Impl.Reference.ReceivingParity

/-! # The signed grouped Taylor read at the auxiliary period -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open PlaneContract

/-- The grouped Taylor coordinates and restored atoms read a prepared shell at prescribed ratios. -/
theorem finiteWindowOrdinaryTrim_coord_eq_of_groupedIncoming_atRatio
    (w : Window) (B : ℝ) (hB : 0 < B) (j : ℕ) (z z' : ℂ)
    (X : Alg (irDim (packet7InitialRadius w.D) B)) (κ : ℝ) (hκ : 0 < κ)
    (U : SelectedPlaneWords) (hU : ∀ y : SelectedScalarInputWord,
      IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*B
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hB
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let Q := nativeReceivingLowModeProjection c B j
    let Q' := nativeReceivingLowModeProjection c B (j+1)
    let read := (basis (irDim c B)).coord u
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
    let d (k : I) := (K k).directions (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
    let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U k.2
    let trim (k : I) := (K k).trim (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
      (nativePositionSourceDegree_le 0)
    let G := nativePositionTrimGeometryT T R hR
    let Y (y : SelectedScalarInputWord) :=
      finiteWindowTransferWord aux (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2) Fin.elim0
        (U y.1.val 0 y.2 Fin.elim0)
    let word (k : I) (dirs : Fin (K k).degree → List (Fin 2)) (μ : VM (K k).degree 0) :=
      nativeSuccessorPairedJetWord c B T a (K k).colors dirs μ
    let scale (k : I) := (1+z')⁻¹ ^ ((K k).degree/2)
    let contact (l : NativePositionLocalLabel 0) (k : I) :=
      nativePositionContactAmplitude (trim k) G (K k).colors (1+z') (ν k) l
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T x l) = 1) →
    (∀ A, read (Q' A) = read A) →
    (∀ v, HasSum (fun y => (basis _).coord v (Q (Y y))) ((basis _).coord v (Q X))) →
    scalarPart (substitute X) = 0 →
    parityMap _ (splitAlg (substitute X)) = splitAlg (substitute X) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c B j z) (substitute X) n)‖) →
    (∀ k, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(ν k).variation) < ⊤) →
    (∀ k b, IsFiniteMeasure ((trim k).measure G (ν k) b).variation) →
    (∀ l, Summable (contact l)) →
    Summable (fun k => read (word k (d k) (ν k))) →
    let branch (k : I) := ∑ b, read (Q (word k ((trim k).directions b)
      (scale k • (trim k).measure G (ν k) b)))
    let localRead (l : NativePositionLocalLabel 0) := (T : ℂ)^2 *
      nativeOrdinaryLabelledRetainedRead c B T a read (nativePositionLocalWordLabels.colors 0 l)
        (fun k => (nativePositionLocalWordLabels.directions 0 l k).map ![(1,0),(0,1)]) 0
    let Z := logNormalized (partialWick (P.shellCovariance c B j z) (expTrunc (substitute X)))
    Summable branch ∧
      (∑' k, branch k) + (∑ l, localRead l * ((∑' k, contact l k) - finiteWindowKineticContacts z' 0 l)) =
        read (Q' (gmt20NativeShellInput P c B z' Z)) := by
  intro c P T R hR hT aux Q Q' read a I K d ν trim G Y word scale contact
    hNeutral hMask hY hScalar hEven hVac hV hRows hContacts hAbs branch localRead Z
  let hPeriod : Fact (0 < T) := ⟨hT⟩
  let hSpatial : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  have hWord (k : I) : finiteWindowTransferWord aux (K k).colors (d k) Fin.elim0 (ν k) =
      word k (d k) (ν k) := by
    rw [show (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 from Subsingleton.elim _ _,
      finiteWindowTransferWord_zeroTransfer_eq_paired]
  have hRaw : HasSum (fun k => read (word k (d k) (ν k))) (read (Z)) := by
    have hAbs' : Summable (fun k => read (finiteWindowTransferWord aux
        (K k).colors (d k) Fin.elim0 (ν k))) := by simpa only [hWord] using hAbs
    have h := finiteWindowOrdinary_rawCoord_hasSum_of_groupedCuts_atRatio w B hB j z X U hU u hu
      hNeutral hMask hY hScalar hEven hVac hAbs'
    change HasSum (fun k => read (finiteWindowTransferWord aux
      (K k).colors (d k) Fin.elim0 (ν k))) (read (Z)) at h
    simpa only [hWord] using h
  have hc : 0 < c := by
    have h := packet7InitialRadius_half_pos w.D
    change 0 < c/2 at h
    linarith
  have hMask₀ (A : Alg (irDim c B)) : read (Q A) = read A := by
    rw [← hMask (Q A)]
    change read (nativeReceivingLowModeProjection c B (j+1)
      (nativeReceivingLowModeProjection c B j A)) = read A
    rw [nativeReceivingLowModeProjection_succ_apply c B hc j, hMask]
  have hScaled : HasSum (fun k => scale k * read (Q (word k (d k) (ν k))))
      ((1+z')⁻¹ ^ (u.card/2) * read (Z)) := by
    refine (hRaw.mul_left ((1+z')⁻¹ ^ (u.card/2))).congr_fun fun k => ?_
    rw [hMask₀]
    by_cases h : u.card = (K k).degree
    · rw [h]
    · have hZero : read (word k (d k) (ν k)) = 0 := by
        rw [← hWord]
        exact finiteWindowTransferWord_coord_eq_zero_of_card_ne aux (K k).colors (d k) Fin.elim0 (ν k) u h
      simp only [hZero, mul_zero]
  let hFinite (k : I) : IsFiniteMeasure (ν k).variation := by
    let hSlots : Nonempty (Fin (K k).degree ⊕ Fin 0) := ⟨.inl ⟨0,(K k).degree_pos⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le
      (R • x)).trans_lt (hV k)
  exact finiteWindowOrdinaryTrim_coord_eq_of_raw_hasSum_atRatio
    (fun k => (K k).degree) d trim w B hB j κ hκ z' Z (fun k => (K k).colors) u ν
    hNeutral hMask hV hRows hContacts hScaled

/-- The auxiliary prepared coordinate is the signed sum of grouped
Taylor branches and restored contacts, after the single kinetic
subtraction at the physical window's outgoing ratio. -/
theorem finiteWindowAuxiliaryOrdinaryTrim_coord_eq_of_groupedIncoming
    (w : Window) (g B : ℝ) (hB : 0 < B) (j : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (U : SelectedPlaneWords) (hU : ∀ y : SelectedScalarInputWord,
      IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*B
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hB
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let X := gmt20NativeShellInput P c B z (ordinary w g j B)
    let Q := nativeReceivingLowModeProjection c B j
    let Q' := nativeReceivingLowModeProjection c B (j+1)
    let read := (basis (irDim c B)).coord u
    let C := P.shellCovariance c B j z
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
    let d (k : I) := (K k).directions (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
    let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U k.2
    let trim (k : I) := (K k).trim (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
      (nativePositionSourceDegree_le 0)
    let G := nativePositionTrimGeometryT T R hR
    let Y (y : SelectedScalarInputWord) :=
      finiteWindowTransferWord aux (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2) Fin.elim0
        (U y.1.val 0 y.2 Fin.elim0)
    let word (k : I) (dirs : Fin (K k).degree → List (Fin 2)) (μ : VM (K k).degree 0) :=
      nativeSuccessorPairedJetWord c B T a (K k).colors dirs μ
    let scale (k : I) := (1+z')⁻¹ ^ ((K k).degree/2)
    let contact (l : NativePositionLocalLabel 0) (k : I) :=
      nativePositionContactAmplitude (trim k) G (K k).colors (1+z') (ν k) l
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T x l) = 1) →
    (∀ A, read (Q' A) = read A) →
    (∀ v, HasSum (fun y => (basis _).coord v (Q (Y y))) ((basis _).coord v (Q X))) →
    scalarPart (ordinary w g j B) = 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    (∀ k, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(ν k).variation) < ⊤) →
    (∀ k b, IsFiniteMeasure ((trim k).measure G (ν k) b).variation) →
    (∀ l, Summable (contact l)) →
    Summable (fun k => read (word k (d k) (ν k))) →
    let branch (k : I) := ∑ b, read (Q (word k ((trim k).directions b)
      (scale k • (trim k).measure G (ν k) b)))
    let localRead (l : NativePositionLocalLabel 0) := (T : ℂ)^2 *
      nativeOrdinaryLabelledRetainedRead c B T a read (nativePositionLocalWordLabels.colors 0 l)
        (fun k => (nativePositionLocalWordLabels.directions 0 l k).map ![(1,0),(0,1)]) 0
    Summable branch ∧
      (∑' k, branch k) + (∑ l, localRead l * ((∑' k, contact l k) - finiteWindowKineticContacts z' 0 l)) =
        read (Q' (gmt20NativeShellInput P c B z' (ordinary w g (j+1) B))) := by
  intro c P T R hR hT aux z z' X Q Q' read C a I K d ν trim G Y word scale contact
    hNeutral hMask hY hScalar hVac
  have hX : scalarPart (substitute X) = 0 := by
    rw [scalarPart_substitute]
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero P c B z _ hScalar
  have hEven : parityMap _ (splitAlg (substitute X)) = splitAlg (substitute X) := by
    have h := packet9ReferenceSubstitute_even
      (packet9ReferenceShellInput_even w.D B z (finiteWindowOrdinary_even w g B j))
    change parityMap _ (substitute X) = substitute X at h
    unfold splitAlg
    rw [Packet7R1.parityMap_exteriorMap, h]
  exact finiteWindowOrdinaryTrim_coord_eq_of_groupedIncoming_atRatio
    w B hB j z z' X κ hκ U hU u hu hNeutral hMask hY hX hEven hVac

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
