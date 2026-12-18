-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryPreparedRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowContactRestore
import all TiltedIsing.Impl.RG.SelectedFiniteWindowKineticContacts
import all TiltedIsing.Impl.Reference.PositionKineticAtoms
import TiltedIsing.Impl.Reference.RecursiveShellReadout
import all TiltedIsing.Impl.Reference.ReceivingContractions
import Mathlib.Tactic

/-! # Ordinary Taylor restoration on the auxiliary receiving grid -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann

/-- On a translation-neutral coordinate the four finite-window kinetic
atoms give the prescribed local quadratic subtraction, with its outgoing
field divisor. -/
theorem finiteWindowKineticContacts_coord_eq_atRatio (w : Window) (z : ℂ)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation (packet7InitialRadius w.D) w.L
      (packet7InitialRadius w.D / 2 * w.L) z l) = 1) :
    let L := w.L
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let read := (basis (irDim c L)).coord u
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    (∑ l : NativePositionLocalLabel 0, (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a read
        (nativePositionLocalWordLabels.colors 0 l)
        (fun k => (nativePositionLocalWordLabels.directions 0 l k).map ![(1,0),(0,1)]) 0 *
        finiteWindowKineticContacts z 0 l) =
      (1 + z)⁻¹ ^ (u.card/2) * read K := by
  classical
  intro L c P T a read K
  have hL : 0 < L := w.pos
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  have hT : 0 < T := Fact.out
  have hc : 0 < c := by
    have : 0 < c/2 := pos_of_mul_pos_left hT hL.le
    linarith
  let ζ := 1 + z
  let C (i : IRPair c L) := read (phi false (irEquiv c L i) * phi true (irEquiv c L i))
  let e : Fin 2 → ℝ × ℝ := ![((1 : ℝ), (0 : ℝ)), (0, 1)]
  have hSum := finiteWindowKineticContacts_sum z (fun l => (T : ℂ)^2 *
    nativeOrdinaryLabelledRetainedRead c L T a read (nativePositionLocalWordLabels.colors 0 l)
      (fun k => (nativePositionLocalWordLabels.directions 0 l k).map ![(1,0),(0,1)]) 0)
  rw [hSum]
  have hR (χ : Bool) (axis : Fin 2) :
      nativeOrdinaryLabelledRetainedRead c L T a read
        (nativePositionLocalWordLabels.colors 0 (nativePositionKineticLabel χ axis))
        (fun k => (nativePositionLocalWordLabels.directions 0
          (nativePositionKineticLabel χ axis) k).map ![(1,0),(0,1)]) 0 =
      ∑ i : IRPair c L, (if decide (i.2 = 1) = χ then
        -(a⁻¹^2 * (((T : ℂ)^2)⁻¹)^2) * referenceDensityTorusRawFourierPhase T i.1.val (-(e axis))
        else 0) * C i :=
    nativePositionKineticPairRead_eq c L T hT a u hNeutral χ axis
  have hKin (χ : Bool) (axis : Fin 2) :
      finiteWindowKineticContacts z 0 (nativePositionKineticLabel χ axis) =
        ζ⁻¹ * z * (if axis = 0 then 1 else Complex.I * (if χ then 1 else -1)) := by
    change (if (1 : Fin 2) = 1 ∧ nativePositionLocalPairColors χ =
      nativePositionLocalPairColors (nativePositionLocalPairColors χ 0).1 then _ else 0) = _
    exact ite_eq_left ⟨rfl, rfl⟩
  have hQuad : read K = ((L : ℂ)^2)⁻¹ * ∑ i : IRPair c L,
      -((0 + ((adaptedMode L i.1.1).1 : ℂ) * (z * Complex.I * P.sqrtDisc) +
        ((adaptedMode L i.1.1).2 : ℂ) * (-z * ((i.2 : ℤ) : ℂ) * P.sqrtDisc)) * C i) := by
    simp only [K, localQuadratic, map_smul, smul_eq_mul, map_sum]
    congr 1
    rw [← Finset.sum_coe_sort (irModes c L), ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [C, phiMode, dite_eq_left i.1.2, phi, gen_anticomm (phiIdx _ true), map_neg]
    ring
  have ha : a⁻¹ ^ 2 = (((c/2)^3 * P.sqrtDisc : ℝ) : ℂ) := by
    simp only [a, inv_inv, ← Complex.ofReal_pow]
    rw [Real.sq_sqrt (mul_nonneg (pow_nonneg (by linarith) _) P.sqrtDisc_pos.le)]
  simp only [hR, hKin, hQuad, Fintype.sum_bool, Fin.sum_univ_two, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hC := coord_phiPair_rescale (irDim c L) u ζ⁻¹ (irEquiv c L i)
  change ζ⁻¹ ^ (u.card/2) * C i = ζ⁻¹ * C i at hC
  obtain ⟨⟨n, hn⟩, w⟩ := i
  simp only [ζ] at hC
  generalize C (⟨n, hn⟩, w) = Ci at hC ⊢
  rw [show ∀ A B : ℂ, (1 + z)⁻¹ ^ (u.card/2) * (A * -(B * Ci)) =
    -(A*B) * ((1 + z)⁻¹ ^ (u.card/2) * Ci) from fun A B => by ring, hC]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rcases Int.units_eq_one_or w with rfl | rfl <;>
  simp only [decide_true, (by decide : decide ((-1 : ℤˣ) = 1) = false), ite_true, ite_false, Bool.true_eq_false,
    Bool.false_eq_true, referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum,
    referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate, adaptedMode, e,
    Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg,
    Prod.snd_neg, smul_eq_mul, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero,
    ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), Units.val_one, Units.val_neg, Int.cast_one,
    Int.cast_neg, ha, T] <;>
  push_cast <;>
  field_simp <;>
  (try simp only [ζ]) <;>
  ring_nf <;>
  (try simp only [Complex.I_sq]) <;>
  ring

/-- Restoring the ordered Taylor atoms to the localized receiving row
gives its original masked coordinate in the actual outgoing field units. -/
private theorem finiteWindowReceivingTrim_restore_maskedCoord_atRatio
    {f : ℕ} {m : Fin 2} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m.val dirs)
    (w : Window) (ζ : ℂ) (j : ℕ) (κ : ℝ) (hκ : 0 < κ)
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
    let scale := ζ⁻¹ ^ (f/2)
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
    (∀ Z, read (Q Z) = read Z) →
    (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂V.variation) < ⊤ →
    (∀ b, IsFiniteMeasure (trim.measure geom V b).variation) →
    (∑ b, read (Q (nativeSuccessorPairedJetWord c L T a β (trim.directions b)
      (scale • trim.measure geom V b)))) +
      nativePositionContactAtomRead trim c L T a geom β ζ read V =
      scale * read (Q (nativeSuccessorPairedJetWord c L T a β dirs V)) := by
  intro c L T R hR hT geom Q read scale hNeutral hMask hV hRows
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
theorem finiteWindowReceivingTrim_hasSum_of_raw_and_contacts_atRatio
    {I : Type} {m : Fin 2} (f : I → ℕ) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (trim : ∀ i, NativePositionTrim (f i) m.val (dirs i))
    (w : Window) (ζ : ℂ) (j : ℕ) (κ : ℝ) (hκ : 0 < κ)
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
  intro c L T R hR hT geom Q read scale contact localRead hNeutral hMask hV hRows hContact hRaw
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hsum : HasSum (fun i => ∑ l, localRead l * contact i l)
      (∑ l, localRead l * ∑' i, contact i l) :=
    hasSum_sum fun l _ => (hContact l).hasSum.mul_left (localRead l)
  refine (hRaw.sub hsum).congr_fun fun i => ?_
  have hi := finiteWindowReceivingTrim_restore_maskedCoord_atRatio (trim i) w ζ j κ hκ a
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

/-- The restored Taylor branches give the prepared coordinate of an algebra input at the outgoing ratio. -/
theorem finiteWindowOrdinaryTrim_coord_eq_of_raw_hasSum_atRatio
    {I : Type} (f : I → ℕ) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (trim : ∀ i, NativePositionTrim (f i) 0 (dirs i))
    (w : Window) (B : ℝ) (hB : 0 < B) (j : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (z : ℂ) (Z : Alg (irDim (packet7InitialRadius w.D) B))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) B)))
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (V i).variation] :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*B
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hB
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let geom := nativePositionTrimGeometryT T R hR
    let Q := nativeReceivingLowModeProjection c B (j+1)
    let Q₀ := nativeReceivingLowModeProjection c B j
    let read := (basis _).coord u
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let scale (n : ℕ) := (1+z)⁻¹ ^ (n/2)
    let contact (i : I) (l : NativePositionLocalLabel 0) :=
      nativePositionContactAmplitude (trim i) geom (β i) (1+z) (V i) l
    let localRead (l : NativePositionLocalLabel 0) := (T : ℂ)^2 *
      nativeOrdinaryLabelledRetainedRead c B T a read (nativePositionLocalWordLabels.colors 0 l)
        (fun k => (nativePositionLocalWordLabels.directions 0 l k).map ![(1,0),(0,1)]) 0
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T x l) = 1) →
    (∀ A, read (Q A) = read A) →
    (∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(V i).variation) < ⊤) →
    (∀ i b, IsFiniteMeasure ((trim i).measure geom (V i) b).variation) →
    (∀ l, Summable (fun i => contact i l)) →
    HasSum (fun i => scale (f i) * read (Q₀ (nativeSuccessorPairedJetWord c B T a (β i)
      (dirs i) (V i)))) (scale u.card * read Z) →
    let branch (i : I) := ∑ b, read (Q₀ (nativeSuccessorPairedJetWord c B T a (β i)
      ((trim i).directions b) (scale (f i) • (trim i).measure geom (V i) b)))
    Summable branch ∧
      (∑' i, branch i) +
        (∑ l, localRead l * ((∑' i, contact i l) - finiteWindowKineticContacts z 0 l)) =
        read (Q (gmt20NativeShellInput P c B z Z)) := by
  classical
  intro c P T R hR hT ht hrt hhalf geom Q Q₀ read a scale contact localRead
    hNeutral hMask hV hRows hContact hRaw branch
  let : Fact (0 < T) := ht
  let : Fact (0 < R*T) := hrt
  let : Fact (0 < (R/2)*T) := hhalf
  have hMask₀ (A : Alg (irDim c B)) : read (Q₀ A) = read A := by
    have hc : 0 < c := by
      have := packet7InitialRadius_half_pos w.D
      dsimp only [c]
      linarith
    rw [← hMask (Q₀ A)]
    change read (nativeReceivingLowModeProjection c B (j+1)
      (nativeReceivingLowModeProjection c B j A)) = read A
    rw [nativeReceivingLowModeProjection_succ_apply c B hc j, hMask]
  let aux : Window := ⟨w.D,B,hB,w.M⟩
  have hBranch : HasSum branch (scale u.card * read Z -
      ∑ l, localRead l * ∑' i, contact i l) :=
    finiteWindowReceivingTrim_hasSum_of_raw_and_contacts_atRatio (m := (0 : Fin 2))
      f dirs trim aux (1+z) j κ hκ a β u V _ hNeutral hMask₀ hV hRows hContact hRaw
  let K := localQuadratic c B (fun _ => 0) (fun ω =>
    (z * Complex.I * P.sqrtDisc, -z * ((ω : ℤ) : ℂ) * P.sqrtDisc))
  have hKin : (∑ l, localRead l * finiteWindowKineticContacts z 0 l) = scale u.card * read K :=
    finiteWindowKineticContacts_coord_eq_atRatio aux z u hNeutral
  refine ⟨hBranch.summable, ?_⟩
  rw [hBranch.tsum_eq, hMask, gmt20NativeShellInput, coord_rescaleEven, map_sub]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hKin]
  change scale u.card * read Z - _ + (_ - scale u.card * read K) =
    scale u.card * read Z - scale u.card * read K
  ring

/-- The grouped local atoms restore the pieces removed by Taylor
localization. Subtracting the kinetic atoms at the prescribed ratio then yields the
prepared coefficient on the next receiving mask. -/
theorem finiteWindowAuxiliaryOrdinaryTrim_coord_eq_of_raw_hasSum
    {I : Type} (f : I → ℕ) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (trim : ∀ i, NativePositionTrim (f i) 0 (dirs i))
    (w : Window) (g B : ℝ) (hB : 0 < B) (j : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) B)))
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (V i).variation] :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*B
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hB
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let geom := nativePositionTrimGeometryT T R hR
    let Q := nativeReceivingLowModeProjection c B (j+1)
    let Q₀ := nativeReceivingLowModeProjection c B j
    let read := (basis _).coord u
    let z := zAt w g (j+1)
    let Z := ordinary w g (j+1) B
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let scale (n : ℕ) := (1+z)⁻¹ ^ (n/2)
    let contact (i : I) (l : NativePositionLocalLabel 0) :=
      nativePositionContactAmplitude (trim i) geom (β i) (1+z) (V i) l
    let localRead (l : NativePositionLocalLabel 0) := (T : ℂ)^2 *
      nativeOrdinaryLabelledRetainedRead c B T a read (nativePositionLocalWordLabels.colors 0 l)
        (fun k => (nativePositionLocalWordLabels.directions 0 l k).map ![(1,0),(0,1)]) 0
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T x l) = 1) →
    (∀ A, read (Q A) = read A) →
    (∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(V i).variation) < ⊤) →
    (∀ i b, IsFiniteMeasure ((trim i).measure geom (V i) b).variation) →
    (∀ l, Summable (fun i => contact i l)) →
    HasSum (fun i => scale (f i) * read (Q₀ (nativeSuccessorPairedJetWord c B T a (β i)
      (dirs i) (V i)))) (scale u.card * read Z) →
    let branch (i : I) := ∑ b, read (Q₀ (nativeSuccessorPairedJetWord c B T a (β i)
      ((trim i).directions b) (scale (f i) • (trim i).measure geom (V i) b)))
    Summable branch ∧
      (∑' i, branch i) +
        (∑ l, localRead l * ((∑' i, contact i l) - finiteWindowKineticContacts z 0 l)) =
        read (Q (gmt20NativeShellInput P c B z Z)) := by
  exact finiteWindowOrdinaryTrim_coord_eq_of_raw_hasSum_atRatio f dirs trim w B hB j κ hκ
    (zAt w g (j+1)) (ordinary w g (j+1) B) β u V

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
