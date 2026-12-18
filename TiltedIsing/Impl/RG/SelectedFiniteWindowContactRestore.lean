-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowKineticContacts
public import TiltedIsing.Impl.Reference.PositionContactSlopeReadout
public import TiltedIsing.Impl.Reference.PositionTorusTrimReadout
import Mathlib.Tactic

/-! # Signed reconstruction of a localized finite-window receiving row -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann

/-- Restoring the ordered Taylor atoms to the localized receiving row
gives its original masked coordinate in the actual outgoing field units. -/
theorem finiteWindowReceivingTrim_restore_maskedCoord
    {f : ℕ} {m : Fin 2} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m.val dirs)
    (w : Window) (g : ℝ) (j : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (a : ℂ) (β : Fin f → Bool × Bool)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L)))
    (V : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure V.variation] :
    let c := packet7InitialRadius w.D
    let L := w.L
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let geom := nativePositionTrimGeometryT T R hR
    let Q := nativeReceivingLowModeProjection c L j
    let read := (basis _).coord u
    let ζ := 1 + zAt w g (j+1)
    let scale := ζ⁻¹ ^ (f/2)
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
    (∀ Z, read (Q Z) = read Z) →
    (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂V.variation) < ⊤ →
    (∀ b, IsFiniteMeasure (trim.measure geom V b).variation) →
    (∑ b, read (Q (nativeSuccessorPairedJetWord c L T a β (trim.directions b)
      (scale • trim.measure geom V b)))) +
      nativePositionContactAtomRead trim c L T a geom β ζ read V =
      scale * read (Q (nativeSuccessorPairedJetWord c L T a β dirs V)) := by
  intro c L T R hR hT geom Q read ζ scale hNeutral hMask hV hRows
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hOne : ∀ b, IsFiniteMeasure (trim.measure geom ((1 : ℂ) • V) b).variation := by
    simpa only [one_smul] using hRows
  have hTrim := trim.scaledMaskedCoord_T c L T R κ hR hκ j a β u hNeutral V hV scale 1 hOne hMask
  simp only [one_smul, one_mul] at hTrim
  rw [hTrim, nativePositionContactAtomRead_eq_contactReadT trim c L T R hR a u hNeutral β ζ V]
  change scale * (_ - trim.contactReadT c L T R hR a β read V) +
    scale * trim.contactReadT c L T R hR a β read V = _
  ring

/-- The masked coordinate of the signed prepared batch groups the local
Taylor atoms by their ordered labels. Each label can be summed separately
before restoring it to the localized rows. -/
theorem finiteWindowReceivingTrim_hasSum_of_raw_and_contacts
    {I : Type} {m : Fin 2} (f : I → ℕ) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (trim : ∀ i, NativePositionTrim (f i) m.val (dirs i))
    (w : Window) (g : ℝ) (j : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (a : ℂ) (β : ∀ i, Fin (f i) → Bool × Bool)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L)))
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (V i).variation] (S : ℂ) :
    let c := packet7InitialRadius w.D
    let L := w.L
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let geom := nativePositionTrimGeometryT T R hR
    let Q := nativeReceivingLowModeProjection c L j
    let read := (basis _).coord u
    let ζ := 1 + zAt w g (j+1)
    let scale (i : I) := ζ⁻¹ ^ (f i/2)
    let contact (i : I) (l : NativePositionLocalLabel m) :=
      nativePositionContactAmplitude (trim i) geom (β i) ζ (V i) l
    let localRead (l : NativePositionLocalLabel m) := (T : ℂ)^2 *
      nativeOrdinaryLabelledRetainedRead c L T a read (nativePositionLocalWordLabels.colors m l)
        (fun k => (nativePositionLocalWordLabels.directions m l k).map ![(1,0),(0,1)]) 0
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
    (∀ Z, read (Q Z) = read Z) →
    (∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(V i).variation) < ⊤) →
    (∀ i b, IsFiniteMeasure ((trim i).measure geom (V i) b).variation) →
    (∀ l, Summable (fun i => contact i l)) →
    HasSum (fun i => scale i * read (Q (nativeSuccessorPairedJetWord c L T a (β i)
      (dirs i) (V i)))) S →
    HasSum (fun i => ∑ b, read (Q (nativeSuccessorPairedJetWord c L T a (β i)
      ((trim i).directions b) (scale i • (trim i).measure geom (V i) b))))
      (S - ∑ l, localRead l * ∑' i, contact i l) := by
  intro c L T R hR hT geom Q read ζ scale contact localRead hNeutral hMask hV hRows hContact hRaw
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hsum : HasSum (fun i => ∑ l, localRead l * contact i l)
      (∑ l, localRead l * ∑' i, contact i l) :=
    hasSum_sum fun l _ => (hContact l).hasSum.mul_left (localRead l)
  refine (hRaw.sub hsum).congr_fun fun i => ?_
  have hi := finiteWindowReceivingTrim_restore_maskedCoord (trim i) w g j κ hκ a
    (β i) u (V i) hNeutral hMask (hV i) (hRows i)
  rw [nativePositionContactAtomRead_eq (trim i) c L T a geom u hNeutral (β i) ζ (V i)] at hi
  have hLocal :
      (∑ l, (T : ℂ)^2 * (nativeOrdinaryLabelledRetainedRead c L T a read
        (nativePositionLocalWordLabels.colors m l)
        (fun k => (nativePositionLocalWordLabels.directions m l k).map ![(1,0),(0,1)])
        0 * contact i l)) = ∑ l, localRead l * contact i l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    exact (mul_assoc _ _ _).symm
  change _ + (∑ l, (T : ℂ)^2 * (_ * contact i l)) = _ at hi
  rw [hLocal] at hi
  exact eq_sub_of_add_eq hi

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
