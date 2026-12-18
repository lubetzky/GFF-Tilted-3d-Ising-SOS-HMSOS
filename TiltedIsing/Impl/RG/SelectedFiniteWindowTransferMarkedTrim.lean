-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
public import TiltedIsing.Impl.Reference.PositionTorusContactReadout
import TiltedIsing.Impl.Reference.PlaneMarkedTrimComplexScale
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetTransport
import Mathlib.Tactic

/-! # The signed first-order Taylor identity at a source carrying transfer -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem markedTaylorRows_sourcePin_ae {f : ℕ}
    (v : ((Fin f ⊕ Fin 1) → ℝ × ℝ) → ((Fin f ⊕ Fin 1) → ℝ × ℝ))
    (hv : Measurable v) (hpin : ∀ x, v x (.inr 0) = 0)
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) (i : Fin f × Fin 2) :
    ∀ᵐ y ∂(nativePositionFirstTaylorRow v U i).variation, y (.inr 0) = 0 := by
  let X := (Fin f ⊕ Fin 1) → ℝ × ℝ
  let K : Set X := {x | x (.inr 0) = 0}
  have hK : MeasurableSet K := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  change ∀ᵐ y ∂(nativePositionFirstTaylorRow v U i).variation, y ∈ K
  apply ae_iff.mpr
  apply (VectorMeasure.variation_apply_eq_zero hK.compl).2
  intro E hE hMeas
  let F (p : X × ℝ) := p.2 • v p.1
  have hF : Measurable F := measurable_snd.smul (hv.comp measurable_fst)
  unfold nativePositionFirstTaylorRow referencePlanar_p115_taylorJetMeasure
  rw [VectorMeasure.map_apply _ hF hMeas]
  have he : F ⁻¹' E = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have h0 : F p ∈ K := by
      change p.2 • v p.1 (.inr 0) = 0
      rw [hpin, smul_zero]
    exact hE hp h0
  rw [he, VectorMeasure.empty]

/-- The actual Taylor branches at the sole source pin reconstruct
the marked transfer test after subtracting its signed local contact.
The source phase on every Taylor segment at that pin is one. -/
theorem finiteWindowTransferWord_markedFirstTrim_coord
    (w : Window) {f : ℕ} (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ)
    [Fact (0 < r * (packet7InitialRadius w.D / 2 * w.L))]
    [Fact (0 < (r/2) * (packet7InitialRadius w.D / 2 * w.L))]
    (β : Fin f → Bool × Bool) (q : Fin 1 → ℤ × ℤ)
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let geom := nativePositionTrimGeometryT T r hr
    let pin : Fin f ⊕ Fin 1 := .inr 0
    let rows := nativePositionFirstTaylorRow (geom.firstLift pin) (geom.firstSigned pin U)
    let contact := nativePositionTrimFirstContact geom pin U
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation) < ⊤ →
    (∑ i, (basis _).coord u (finiteWindowTransferWord w β (nativeSquareFirstTrimDirs i) q (rows i))) =
      (basis _).coord u (finiteWindowTransferWord w β (fun _ => []) q U) -
        (T : ℂ)^2 * (nativeCenteredRetainedRead c w.L T a ((basis _).coord u) f β 0 * contact) := by
  classical
  intro c T a geom pin rows contact h hU
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  obtain ⟨b, J, _, hRows, _, hBound, _, hTaylor⟩ :=
    exists_nativeJetSquareFirstTrimBranches c w.L T r κ hr hκ pin
  have hRow : J U = rows := (hRows U).2
  have hb : b U = contact := (hRows U).1
  let (k : Fin f × Fin 2) : IsFiniteMeasure (J U k).variation := by
    let : Nonempty (Fin f ⊕ Fin 1) := ⟨pin⟩
    constructor
    have hMass := (hBound U k).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU)
    refine lt_of_le_of_lt ?_ hMass
    rw [← lintegral_one]
    exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le ((r/2)*T) κ hκ.le _
  let X := (Fin f ⊕ Fin 1) → ℝ × ℝ
  let R (d : Fin f → List (ℝ × ℝ)) (y : X) :=
    nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u) β d (y ∘ Sum.inl)
  let F (d : Fin f → List (ℝ × ℝ)) (y : X) :=
    R d y * (∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹)
  have hPin (y : X) (hy : y (.inr 0) = 0) (d : Fin f → List (ℝ × ℝ)) :
      F d y = R d y := by
    simp only [F, Fin.prod_univ_one, hy, finiteWindowTransferCharacter,
      referenceDensityTorusRawFourierPhase, neg_zero, Prod.fst_zero, Prod.snd_zero,
      mul_zero, add_zero, Complex.ofReal_zero, sub_zero, Complex.exp_zero, inv_one, mul_one]
  have hRaw (x : X) : R (fun _ => []) (fun l => x l - x pin) = F (fun _ => []) x := by
    let y : X := fun l => x l + -x pin
    have h0 : y (.inr 0) = 0 := add_neg_cancel _
    simpa only [y, sub_eq_add_neg] using (hPin y h0 _).symm.trans (finiteWindowTransferTest_translate
      c w.L T a u β (fun _ => []) q x (-x pin) (h _))
  have hBranch (i : Fin f × Fin 2) :
      ∀ᵐ y ∂(J U i).variation, y (.inr 0) = 0 := by
    let v := (exists_nativeJet_scaledCoherentLift T r hr pin).choose
    have he : J U i = nativePositionFirstTaylorRow v (nativePositionFirstSigned T pin v U) i :=
      congrFun (hRows U).2 i
    have huv := (exists_nativeJet_scaledCoherentLift T r hr pin).choose_spec
    rw [he]
    exact markedTaylorRows_sourcePin_ae v huv.1 huv.2.1 _ i
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  have hDir (i : Fin f × Fin 2) (l : Fin f) :
      (nativeSquareFirstTrimDirs i l).map E = if l = i.1 then [E i.2] else [] := by
    by_cases hl : l = i.1 <;> simp [nativeSquareFirstTrimDirs, hl]
  have hTay := hTaylor U hU a β ((basis _).coord u)
  dsimp only at hTay
  have hNil (x : X) :
      nativeCenteredRetainedRead c w.L T a ((basis _).coord u) f β (x ∘ Sum.inl) =
      R (fun _ => []) x := by
    simp only [R, nativeOrdinaryLabelledRetainedRead, nativeCenteredRetainedRead,
      nativeOrdinaryOccurrenceJet_nil]
  have hCent (x : X) :
      nativeCenteredRetainedRead c w.L T a ((basis _).coord u) f β
        ((fun l => x l - x pin) ∘ Sum.inl) = F (fun _ => []) x :=
    (hNil _).trans (hRaw x)
  simp_rw [hCent] at hTay
  have hEq (i : Fin f × Fin 2) :
      (basis _).coord u (finiteWindowTransferWord w β (nativeSquareFirstTrimDirs i) q (J U i)) =
      (T : ℂ)^2 * ∫ᵛ y, R (fun l => if l = i.1 then [E i.2] else []) y
        ∂[ContinuousLinearMap.mul ℝ ℂ; J U i] := by
    rw [finiteWindowTransferWord_coord_eq_area_mul_pinned w β _ q _ u h]
    let d (l : Fin f) := if l = i.1 then [E i.2] else []
    have he : (fun l => (nativeSquareFirstTrimDirs i l).map E) = d := funext (hDir i)
    change (T : ℂ)^2 * (∫ᵛ y, F (fun l => (nativeSquareFirstTrimDirs i l).map E) y
      ∂[ContinuousLinearMap.mul ℝ ℂ; J U i]) =
      (T : ℂ)^2 * (∫ᵛ y, R d y ∂[ContinuousLinearMap.mul ℝ ℂ; J U i])
    rw [he]
    congr 1
    apply VectorMeasure.integral_congr_ae
    exact (hBranch i).mono fun y hy => hPin y hy d
  rw [← hRow, ← hb, finiteWindowTransferWord_coord_eq_area_mul_pinned w β _ q _ u h]
  simp_rw [hEq, ← Finset.mul_sum]
  rw [← mul_sub]
  exact congrArg ((T : ℂ)^2 * ·) hTay.symm

/-- The scalar normalization on a measure passes through Haar
restoration and the transfer-tested coordinate. -/
theorem finiteWindowTransferWord_coord_smul
    (w : Window) {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (q : Fin m → ℤ × ℤ) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] (η : ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    (basis _).coord u (finiteWindowTransferWord w β dirs q (η • U)) =
      η * (basis _).coord u (finiteWindowTransferWord w β dirs q U) := by
  let c := packet7InitialRadius w.D
  let T := c/2*w.L
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  let d (l : Fin f) : List (ℝ × ℝ) := (dirs l).map ![(1,0),(0,1)]
  let F (y : (Fin f ⊕ Fin m) → ℝ × ℝ) :=
    nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u) β d (y ∘ Sum.inl) *
      ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
  let V := referenceUV_restoreCoefficient T U
  let : IsFiniteMeasure V.variation := isFiniteMeasure_of_le _
    (referenceUV_restoreCoefficient_variation_le T U)
  obtain ⟨hF, B, hB⟩ := finiteWindowTransferTest_measurable_bounded c w.L T a u β d q
  simp_rw [finiteWindowTransferWord_coord]
  change (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (η • U)]) =
    η * ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; V]
  rw [referenceUV_restoreCoefficient_smul]
  exact vectorIntegral_smul_complexMeasure V η F hF
    (Integrable.of_bound hF.aestronglyMeasurable B (Filter.Eventually.of_forall hB))

/-- A local contact at the common source pin reads as the ordered
contact word times one Haar area and the signed contact amplitude. -/
theorem finiteWindowTransferWord_coord_dirac_zero
    (w : Window) {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (q : Fin m → ℤ × ℤ) (η : ℂ) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (basis _).coord u (finiteWindowTransferWord w β dirs q (VectorMeasure.dirac 0 η)) =
      (T : ℂ)^2 * (nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u)
        β (fun l => (dirs l).map ![(1,0),(0,1)]) 0 * η) := by
  intro c T a h
  rw [finiteWindowTransferWord_coord_eq_area_mul_pinned w β dirs q _ u h,
    VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply']
  simp only [Pi.zero_apply, finiteWindowTransferCharacter,
    referenceDensityTorusRawFourierPhase, neg_zero, Prod.fst_zero, Prod.snd_zero,
    mul_zero, add_zero, Complex.ofReal_zero, sub_zero, Complex.exp_zero, inv_one,
    Finset.prod_const_one, mul_one]
  rfl

/-- With the actual outgoing field division, the sum of the one-source
Taylor branches and the restored Dirac contact is exactly the prepared
coordinate of the untrimmed row. -/
theorem finiteWindowTransferWord_markedFirstTrim_restore_coord
    (w : Window) {f : ℕ} (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ)
    [Fact (0 < r * (packet7InitialRadius w.D / 2 * w.L))]
    [Fact (0 < (r/2) * (packet7InitialRadius w.D / 2 * w.L))]
    (β : Fin f → Bool × Bool) (q : Fin 1 → ℤ × ℤ) (ζ : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let geom := nativePositionTrimGeometryT T r hr
    let pin : Fin f ⊕ Fin 1 := .inr 0
    let J := nativePositionFirstTaylorRow (geom.firstLift pin) (geom.firstSigned pin U)
    let b := nativePositionTrimFirstContact geom pin U
    let s := ζ⁻¹ ^ (f/2)
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation) < ⊤ →
    (∀ i, IsFiniteMeasure (J i).variation) →
    (∑ i, (basis _).coord u (finiteWindowTransferWord w β (nativeSquareFirstTrimDirs i) q (s • J i))) +
      (basis _).coord u (finiteWindowTransferWord w β (fun _ => []) q (VectorMeasure.dirac 0 (s*b))) =
      (basis _).coord u (finiteWindowTransferWord w β (fun _ => []) q (s • U)) := by
  intro c T geom pin J b s h hU hJ
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let _ (i : Fin f × Fin 2) : IsFiniteMeasure (J i).variation := hJ i
  have hTrim := finiteWindowTransferWord_markedFirstTrim_coord w r κ hr hκ β q U u h hU
  simp_rw [finiteWindowTransferWord_coord_smul, ← Finset.mul_sum]
  rw [finiteWindowTransferWord_coord_dirac_zero w β _ q (s*b) u h]
  change s * (∑ i, (basis _).coord u
      (finiteWindowTransferWord w β (nativeSquareFirstTrimDirs i) q (J i))) + _ = _
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  change (∑ i, (basis _).coord u
    (finiteWindowTransferWord w β (nativeSquareFirstTrimDirs i) q (J i))) =
      (basis _).coord u (finiteWindowTransferWord w β (fun _ => []) q U) -
        (T : ℂ)^2 * (nativeCenteredRetainedRead c w.L T a ((basis _).coord u) f β 0 * b) at hTrim
  rw [hTrim]
  have hRead : nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u) β
      (fun l => (([] : List (Fin 2)).map ![(1,0),(0,1)])) 0 =
      nativeCenteredRetainedRead c w.L T a ((basis _).coord u) f β 0 := by
    simp only [List.map_nil, nativeOrdinaryLabelledRetainedRead, nativeCenteredRetainedRead,
      nativeOrdinaryOccurrenceJet_nil]
  change s * (_ - (T : ℂ)^2 * (_ * b)) + (T : ℂ)^2 *
    (nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u) β
      (fun l => (([] : List (Fin 2)).map ![(1,0),(0,1)])) 0 * (s*b)) = _
  rw [hRead]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
