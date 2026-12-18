-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryTrimRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.ReceivingContractions

/-! # Restored ordinary Taylor sums on full coordinates -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann

/-- Every infrared mode lies on the initial receiving mask. -/
theorem finiteWindow_receivingZero_coord (c L : ℝ) (u : Finset (Fin (4 * irDim c L)))
    (X : Alg (irDim c L)) :
    (basis _).coord u (nativeReceivingLowModeProjection c L 0 X) = (basis _).coord u X := by
  classical
  have hMode (i : Fin (irDim c L)) : i ∈ lowShellModes c L 0 := by
    have hi := ((irEquiv c L).symm i).1.property
    unfold irModes at hi
    have hq := (Finset.mem_filter.mp hi).2
    simpa only [lowShellModes, Finset.mem_filter, Finset.mem_univ, true_and, pow_zero, div_one]
      using hq.le
  simp only [nativeReceivingLowModeProjection_eq, Module.Basis.coord_apply, repr_torus,
    hMode, ite_true, Finset.prod_const_one, one_mul]

/-- Restore the finite Taylor contacts at the actual shell radius without
projecting the outgoing coordinate. The scale factor is the outgoing field
division for that cut. -/
theorem finiteWindowOrdinaryTrim_restore_fullCoord
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 0 dirs)
    (c L T R κ : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (a ζ : ℂ) (β : Fin f → Bool × Bool)
    (u : Finset (Fin (4*irDim c L)))
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let G := nativePositionTrimGeometryT T R hR
    let read := (basis _).coord u
    let scale := ζ⁻¹ ^ (f/2)
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T x l) = 1) →
    (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) < ⊤ →
    (∀ b, IsFiniteMeasure (trim.measure G U b).variation) →
    (∑ b, read (nativeSuccessorPairedJetWord c L T a β (trim.directions b)
      (scale • trim.measure G U b))) +
      nativePositionContactAtomRead (m := (0 : Fin 2)) trim c L T a G β ζ read U =
      scale * read (nativeSuccessorPairedJetWord c L T a β dirs U) := by
  intro G read scale hNeutral hWeight hRows
  have hOne : ∀ b, IsFiniteMeasure (trim.measure G ((1 : ℂ) • U) b).variation := by
    simpa only [one_smul] using hRows
  have hTrim := trim.scaledMaskedCoord_T c L T R κ hR hκ 0 a β u hNeutral U hWeight
    scale 1 hOne (finiteWindow_receivingZero_coord c L u)
  simp only [finiteWindow_receivingZero_coord, one_mul, one_smul] at hTrim
  rw [hTrim, nativePositionContactAtomRead_eq_contactReadT (m := (0 : Fin 2)) trim c L T R hR a u hNeutral β ζ U]
  change scale * (_ - trim.contactReadT c L T R hR a β read U) +
    scale * trim.contactReadT c L T R hR a β read U = _
  ring

/-- Sum the full ordinary Taylor branches and the signed compensating local
atoms to the prepared coordinate at the next shell. In the local terms,
the outgoing field division is included before the kinetic subtraction. -/
theorem finiteWindowOrdinaryTrim_coord_eq_of_fullRawSum
    {I : Type} (f : I → ℕ) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (trim : ∀ i, NativePositionTrim (f i) 0 (dirs i))
    (w : Window) (g : ℝ) (j : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L)))
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (V i).variation] :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let G := nativePositionTrimGeometryT T R hR
    let read := (basis (irDim c w.L)).coord u
    let z := zAt w g (j+1)
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let scale (n : ℕ) := (1+z)⁻¹ ^ (n/2)
    let contact (i : I) (l : NativePositionLocalLabel 0) :=
      nativePositionContactAmplitude (trim i) G (β i) (1+z) (V i) l
    let localRead (l : NativePositionLocalLabel 0) := (T : ℂ)^2 *
      nativeOrdinaryLabelledRetainedRead c w.L T a read (nativePositionLocalWordLabels.colors 0 l)
        (fun k => (nativePositionLocalWordLabels.directions 0 l k).map ![(1,0),(0,1)]) 0
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1) →
    (∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(V i).variation) < ⊤) →
    (∀ i b, IsFiniteMeasure ((trim i).measure G (V i) b).variation) →
    (∀ l, Summable (fun i => contact i l)) →
    HasSum (fun i => read (TwoRun.finiteWindowTransferWord w (β i) (dirs i) Fin.elim0 (V i)))
      (read (ordinary w g (j+1) w.L)) →
    let branch (i : I) := ∑ b, read (nativeSuccessorPairedJetWord c w.L T a (β i)
      ((trim i).directions b) (scale (f i) • (trim i).measure G (V i) b))
    Summable branch ∧
      (∑' i, branch i) +
        (∑ l, localRead l * ((∑' i, contact i l) - finiteWindowKineticContacts z 0 l)) =
        read (gmt20NativeShellInput P c w.L z (ordinary w g (j+1) w.L)) := by
  classical
  intro c P T R hR hT G read z a scale contact localRead
    hNeutral hWeight hRows hContact hRaw branch
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let Z := ordinary w g (j+1) w.L
  have hScaled : HasSum (fun i => scale (f i) *
      read (nativeSuccessorPairedJetWord c w.L T a (β i) (dirs i) (V i))) (scale u.card * read Z) := by
    refine (hRaw.mul_left (scale u.card)).congr_fun fun i => ?_
    have hWord : TwoRun.finiteWindowTransferWord w (β i) (dirs i) Fin.elim0 (V i) =
        nativeSuccessorPairedJetWord c w.L T a (β i) (dirs i) (V i) := by
      rw [show (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 from Subsingleton.elim _ _,
        TwoRun.finiteWindowTransferWord_zeroTransfer_eq_paired]
    by_cases h : u.card = f i
    · rw [hWord, h]
    · have hZero := TwoRun.finiteWindowTransferWord_coord_eq_zero_of_card_ne
        w (β i) (dirs i) Fin.elim0 (V i) u h
      change read (TwoRun.finiteWindowTransferWord w (β i) (dirs i) Fin.elim0 (V i)) = 0 at hZero
      rw [← hWord, hZero, mul_zero, mul_zero]
  have hLocal : HasSum (fun i => ∑ l, localRead l * contact i l)
      (∑ l, localRead l * ∑' i, contact i l) :=
    hasSum_sum fun l _ => (hContact l).hasSum.mul_left (localRead l)
  have hBranch : HasSum branch (scale u.card * read Z - ∑ l, localRead l * ∑' i, contact i l) := by
    refine (hScaled.sub hLocal).congr_fun fun i => ?_
    have hi := finiteWindowOrdinaryTrim_restore_fullCoord (trim i) c w.L T R κ
      hR hκ a (1+z) (β i) u (V i) hNeutral (hWeight i) (hRows i)
    rw [nativePositionContactAtomRead_eq (m := (0 : Fin 2)) (trim i) c w.L T a G u hNeutral (β i) (1+z) (V i)] at hi
    have hEq : branch i + (∑ l, localRead l * contact i l) =
        scale (f i) * read (nativeSuccessorPairedJetWord c w.L T a (β i) (dirs i) (V i)) := by
      simpa only [branch, localRead, contact, mul_assoc] using hi
    exact eq_sub_of_add_eq hEq
  let K := localQuadratic c w.L (fun _ => 0) (fun ω =>
    (z * Complex.I * P.sqrtDisc, -z * ((ω : ℤ) : ℂ) * P.sqrtDisc))
  have hKin : (∑ l, localRead l * finiteWindowKineticContacts z 0 l) = scale u.card * read K :=
    finiteWindowKineticContacts_coord_eq_atRatio w z u hNeutral
  refine ⟨hBranch.summable, ?_⟩
  rw [hBranch.tsum_eq, gmt20NativeShellInput, coord_rescaleEven, map_sub]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hKin]
  change scale u.card * read Z - _ + (_ - scale u.card * read K) =
    scale u.card * read Z - scale u.card * read K
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
