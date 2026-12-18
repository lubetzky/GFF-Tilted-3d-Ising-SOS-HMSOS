-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactRowsReadout
public import TiltedIsing.Impl.Reference.PositionShellContactDecomposition
public import TiltedIsing.Impl.Reference.PositionCarryContactVariation
import TiltedIsing.Impl.Reference.PositionShellFinite
import Mathlib.Tactic

/-! # Summability of the torus Taylor contacts on the activity range

On the selected torus, at fixed depth and on the activity range of the
incoming sector masses, the carried, proper unary and positive-order
contact amplitudes of the common shell are absolutely summable label by
label. The contact rows then restore the finite torus contacts of every
carried and contracted row without further hypotheses. -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A zero-order tuple has the same contracted contacts as the proper
unary subsets of its single input. -/
theorem nativePositionConnectedContactRowT_order_zero
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    {m : Fin 2} (l : NativePositionLocalLabel m) (Y : NativePositionWords labels)
    (p : NativePositionShellTuple I m 0) :
    (∑' K, nativePositionConnectedContactRowT labels D g j L l Y p K) =
      ∑' K, nativePositionUnaryContactRowT labels D g j L l Y (p 0) K := by
  classical
  let Input := Σ f : ℕ, Σ src : ℕ,
    (Fin f → Bool × Bool) × (Fin f → List (Fin 2)) ×
    VectorMeasure ((Fin f ⊕ Fin src) → ℝ × ℝ) ℂ × ℂ
  let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let ζ := if m = 0 then nativeDivisor D g (j+1) else 1
  let packed (k : Fin 1) : Input :=
    let n := nativePositionTupleSector m k
    ⟨labels.degree n (p k), n.val, labels.colors n (p k), labels.directions n (p k), Y n (p k), d n⟩
  let i : I m := p 0
  let single : Input :=
    ⟨labels.degree m i, m.val, labels.colors m i, labels.directions m i, Y m i, d m⟩
  have hPacked : packed = fun _ => single := by
    funext k
    rw [Subsingleton.elim k 0]
    rfl
  let sum (w : Fin 1 → Input) : ℂ :=
    let f k := (w k).1
    let src k := (w k).2.1
    let β k := (w k).2.2.1
    let dirs k := (w k).2.2.2.1
    let μ k := (w k).2.2.2.2.1
    let scale k := (w k).2.2.2.2.2
    if h : src 0 = m.val then
      ∑' K : {K : NativePositionRetainedSubset f β // 0 < K.pairs},
        let raw := K.val.coefficient (nativePositionShellGeometryT D g j L) 0 dirs
          (fun l => ⟨0, Fin.cast h.symm l⟩) μ scale 1
        nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le m))
          (nativePositionTrimGeometryT ((packet7InitialRadius D / 2) * L) ((2 : ℝ)^j)⁻¹
            (inv_pos.mpr (pow_pos zero_lt_two _))) K.val.colors ζ raw l
    else 0
  have hFactor : (if m = 0 then ((0+1 : ℕ) : ℂ)⁻¹ else 1) = 1 := by simp
  have hLeft :
      (∑' K, nativePositionConnectedContactRowT labels D g j L l Y p K) = sum packed := by
    have hSrc : (packed 0).2.1 = m.val := rfl
    simp only [sum, dite_eq_left hSrc, nativePositionConnectedContactRowT, hFactor]
    rfl
  rw [hLeft, hPacked]
  have hSrc : single.2.1 = m.val := rfl
  simp only [sum, dite_eq_left hSrc, nativePositionUnaryContactRowT]
  rfl

/-- The finite torus contacts of the carried and contracted rows are
summable in the carried label, in the tuple at each order and in the
order, when the contact amplitudes are summable label by label. -/
theorem nativePositionShellContactReadT_summable_of_summable
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geometry : NativePositionShellGeometry)
    (c L T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r) (a : ℂ)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (markedInputDivisor ordinaryOutputDivisor : ℂ) (U : NativePositionWords labels) (m : Fin 2)
    [∀ i, IsFiniteMeasure (U m i).variation] :
    let read := (basis _).coord u
    let trimGeometry := nativePositionTrimGeometryT T r hr
    let d (n : Fin 2) := if n = 0 then (1 : ℂ) else markedInputDivisor⁻¹
    let ζ := if m = 0 then ordinaryOutputDivisor else 1
    let raw (r' : ℕ) (p : NativePositionShellTuple I m r')
        (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
          (fun i => labels.colors _ (p i))) :=
      K.coefficient geometry 0 (fun i => labels.directions _ (p i)) nativePositionTupleSource
        (fun i => U _ (p i)) (fun i => d (nativePositionTupleSector m i))
        (if m = 0 then ((r'+1 : ℕ) : ℂ)⁻¹ else 1)
    let ampC (i : I m) (l : NativePositionLocalLabel m) :=
      nativePositionContactAmplitude (nativePositionCarryTrim labels i)
        trimGeometry (labels.colors m i) ζ (d m ^ (labels.degree m i/2) • U m i) l
    let ampW (r' : ℕ) (p : NativePositionShellTuple I m r')
        (K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
          (fun i => labels.colors _ (p i)) // 0 < K.pairs})
        (l : NativePositionLocalLabel m) :=
      nativePositionContactAmplitude (K.val.trim (fun i => labels.directions _ (p i))
        (nativePositionSourceDegree_le m)) trimGeometry K.val.colors ζ (raw r' p K.val) l
    let wick (r' : ℕ) (p : NativePositionShellTuple I m r') :=
      ∑ K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
          (fun i => labels.colors _ (p i)) // 0 < K.pairs},
        ζ⁻¹ ^ (K.val.degree/2) *
          (K.val.trim (fun i => labels.directions _ (p i))
            (nativePositionSourceDegree_le m)).contactReadT c L T r hr a K.val.colors read
              (raw r' p K.val)
    (∀ r' p K, IsFiniteMeasure (raw r' p K).variation) →
    (∀ l, Summable fun i => ampC i l) →
    (∀ l, Summable fun r' => ∑' p, ∑' K, ampW r' p K l) →
    (∀ l r', Summable fun p => ∑' K, ampW r' p K l) →
    (Summable fun i : I m => ζ⁻¹ ^ (labels.degree m i/2) *
      (nativePositionCarryTrim labels i).contactReadT c L T r hr a (labels.colors m i) read
        (d m ^ (labels.degree m i/2) • U m i)) ∧
    (∀ r', Summable (wick r')) ∧ Summable fun r' => ∑' p, wick r' p := by
  classical
  intro read trimGeometry d ζ raw ampC ampW wick hRaw hSC hSR hSP
  let ρ (l : NativePositionLocalLabel m) : ℂ := (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead
    c L T a read (nativePositionLocalWordLabels.colors m l)
    (fun i => (nativePositionLocalWordLabels.directions m l i).map ![(1,0),(0,1)]) 0
  have hRow {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m.val dirs)
      (β : Fin f → Bool × Bool) (V : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure V.variation] :
      ζ⁻¹ ^ (f/2) * trim.contactReadT c L T r hr a β read V =
        ∑ l, ρ l * nativePositionContactAmplitude trim trimGeometry β ζ V l := by
    rw [← nativePositionContactAtomRead_eq_contactReadT trim c L T r hr a u hNeutral β ζ V,
      nativePositionContactAtomRead_eq trim c L T a _ u hNeutral β ζ V]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact (mul_assoc _ _ _).symm
  have hWick (r' : ℕ) (p : NativePositionShellTuple I m r') :
      wick r' p = ∑ l, ρ l * ∑' K, ampW r' p K l := by
    simp_rw [tsum_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    have := hRaw r' p K.val
    exact hRow _ _ _
  have hTuples (r' : ℕ) : Summable (wick r') := by
    rw [show wick r' = fun p => ∑ l, ρ l * ∑' K, ampW r' p K l from funext (hWick r')]
    exact summable_sum fun l _ => (hSP l r').mul_left (ρ l)
  refine ⟨?_, hTuples, ?_⟩
  · simp_rw [hRow]
    exact summable_sum fun l _ => (hSC l).mul_left (ρ l)
  · have hEq (r' : ℕ) : (∑' p, wick r' p) = ∑ l, ρ l * ∑' p, ∑' K, ampW r' p K l := by
      simp_rw [hWick r']
      rw [Summable.tsum_finsetSum (fun l _ => (hSP l r').mul_left (ρ l))]
      exact Finset.sum_congr rfl fun l _ => tsum_mul_left
    simp_rw [hEq]
    exact summable_sum fun l _ => (hSR l).mul_left (ρ l)

/-- On the selected torus and the activity range of the incoming sector
masses, the ordered contact atoms of the Taylor contacts of the common
shell restore, on a translation-neutral coordinate, the finite torus
contacts of every carried and every contracted row. -/
theorem selectedPositionTorusShellTaylorContacts_atomRead
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (a A : ℝ), 0 < a → 0 < A → a + A/4 ≤ A →
      Γ ≤ (A/4)^2 → a + 4 * Real.sqrt Γ ≤ A →
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      let spatial (n : Fin 2) (i : I n)
          (Y : VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂Y.variation
      (∀ n i, spatial n i (U n i) < ⊤) →
      let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let price (n : Fin 2) (i : I n)
          (Y : VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        nativeJetMass (T L) κ A R R (labels.directions n i) (d n ^ (labels.degree n i/2) • Y)
      (∀ n, (∑' i, price n i (U n i)) < ⊤) →
      ENNReal.ofReal θ * (∑' i, price 0 i (U 0 i)) ≤ 1/2 →
      ∀ (c : ℝ) (α : ℂ) (u : Finset (Fin (4*irDim c L))),
      (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L (T L) z l) = 1) →
      ∀ m : Fin 2,
      let read := (basis _).coord u
      let geometry := nativePositionShellGeometryT D g j L
      let trimGeometry := nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _))
      let ζ := if m = 0 then nativeDivisor D g (j+1) else 1
      let raw (r' : ℕ) (p : NativePositionShellTuple I m r')
          (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
            (fun i => labels.colors _ (p i))) :=
        K.coefficient geometry 0 (fun i => labels.directions _ (p i)) nativePositionTupleSource
          (fun i => U _ (p i)) (fun i => d (nativePositionTupleSector m i))
          (if m = 0 then ((r'+1 : ℕ) : ℂ)⁻¹ else 1)
      let carry (i : I m) := ζ⁻¹ ^ (labels.degree m i/2) *
        (nativePositionCarryTrim labels i).contactReadT c L (T L) R
          (inv_pos.mpr (pow_pos zero_lt_two _)) α (labels.colors m i) read
          (d m ^ (labels.degree m i/2) • U m i)
      let wick (r' : ℕ) (p : NativePositionShellTuple I m r') :=
        ∑ K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
            (fun i => labels.colors _ (p i)) // 0 < K.pairs},
          ζ⁻¹ ^ (K.val.degree/2) *
            (K.val.trim (fun i => labels.directions _ (p i))
              (nativePositionSourceDegree_le m)).contactReadT c L (T L) R
                (inv_pos.mpr (pow_pos zero_lt_two _)) α K.val.colors read
                (raw r' p K.val)
      ((∑ l : NativePositionLocalLabel m, read (nativeSuccessorPairedJetWord c L (T L) α
          (nativePositionLocalWordLabels.colors m l) (nativePositionLocalWordLabels.directions m l)
          (VectorMeasure.dirac
            (0 : (Fin (nativePositionLocalWordLabels.degree m l) ⊕ Fin m.val) → ℝ × ℝ)
            (nativePositionShellTaylorContacts labels geometry trimGeometry
              (nativeDivisor D g j) (nativeDivisor D g (j+1)) U m l)))) =
        (∑' i : I m, carry i) + ∑' r' : ℕ, ∑' p : NativePositionShellTuple I m r', wick r' p) ∧
      Summable carry ∧ (∀ r', Summable (wick r')) ∧ Summable fun r' => ∑' p, wick r' p := by
  classical
  obtain ⟨Γp, κp, hΓp, hκp, hProper⟩ :=
    selectedPositionTorusProperUnaryContact_difference_enorm_le_of_inputMass P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hSeries⟩ :=
    selectedPositionTorusConnectedContactSeries_difference_enorm_le_of_activity P
  obtain ⟨κf, hκf, hFin⟩ := selectedPositionTorusSubsetCoefficient_finite_weighted P
  refine ⟨θ, max Γp Γc, min κp (min κc κf), hθ, hΓp.trans (le_max_left _ _),
    lt_min hκp (lt_min hκc hκf), ?_⟩
  intro chart g j D R T hz L hL _ _ _ κ hκ hcap I labels U a A ha hA hUnaryReserve hGram
    hConnectedReserve hDirs spatial hU d price hE hSmall c α u hNeutral m read geometry
    trimGeometry ζ raw carry wick
  have hR : 0 < R := by dsimp [R]; positivity
  have hFinite (n : Fin 2) (i : I n) : IsFiniteMeasure (U n i).variation := by
    let _ : Nonempty (Fin (labels.degree n i) ⊕ Fin n.val) := ⟨.inl ⟨0, labels.positive n i⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T L) κ hκ.le _).trans_lt
      (hU n i)
  have hFin' : ∀ i : I m, IsFiniteMeasure (U m i).variation := hFinite m
  -- the raw contracted rows are finite
  have hRaw (r' : ℕ) (p : NativePositionShellTuple I m r')
      (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))) : IsFiniteMeasure (raw r' p K).variation := by
    have : ∀ k, IsFiniteMeasure (U _ (p k)).variation := fun k => hFinite _ (p k)
    exact (hFin chart g j hz hL κ hκ.le ((hcap.trans (min_le_right _ _)).trans (min_le_right _ _))
      K 0 (fun i => labels.directions _ (p i)) (fun k => hDirs _ (p k))
      (fun k => labels.even _ (p k)) nativePositionTupleSource
      (fun i => d (nativePositionTupleSector m i)) _ (fun i => U _ (p i))
      (fun k => hU _ (p k))).1
  -- carried contacts
  have hCarry (l : NativePositionLocalLabel m) :
      Summable fun i : I m => nativePositionContactAmplitude (nativePositionCarryTrim labels i)
        trimGeometry (labels.colors m i) ζ (d m ^ (labels.degree m i/2) • U m i) l :=
    (nativePositionCarryContacts_difference_enorm_le_of_inputMass labels m (T L) κ R A hR hκ hA
      (d m) ζ U U l (hE m) (hE m)).1.of_norm
  -- positive-order contacts
  have hSmall' : ENNReal.ofReal θ * (∑' i, max (price 0 i (U 0 i)) (price 0 i (U 0 i))) ≤ 1/2 := by
    simpa only [max_self] using hSmall
  have hE' (n : Fin 2) : (∑' i, max (price n i (U n i)) (price n i (U n i))) < ⊤ := by
    simpa only [max_self] using hE n
  have hConnectedReserve' : a + 4 * Real.sqrt Γc ≤ A :=
    (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (le_max_right Γp Γc)) (by norm_num : (0 : ℝ) ≤ 4))).trans hConnectedReserve
  have hAbs (l : NativePositionLocalLabel m) :
      (∑' n : ℕ, ∑' h : I m, ∑' q : Fin (n+1) → I 0, ∑' K,
        ‖nativePositionConnectedContactRowT labels D g j L l U (nativePositionRootedTuple h q) K‖ₑ)
          < ⊤ := by
    have hS := (hSeries chart g j hz hL κ hκ ((hcap.trans (min_le_right _ _)).trans (min_le_left _ _))
      labels U U hDirs m l a A ha hConnectedReserve' hU hU hSmall').1
    refine hS.trans_lt ?_
    refine ENNReal.mul_lt_top (by finiteness) (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) (hE' m)) (hE' 0))
  have hOrders (l : NativePositionLocalLabel m) :=
    (nativePositionConnectedTaylorContacts_difference_enorm_le_of_summable labels D g j L l U U
      (hAbs l) (hAbs l)).1
  -- proper unary contacts
  have hUnary (l : NativePositionLocalLabel m) :
      Summable fun i : I m => ∑' K, nativePositionUnaryContactRowT labels D g j L l U i K := by
    let cost := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
      ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)
    let C := cost * ENNReal.ofReal (16*Γp/A^2) * ENNReal.ofReal (R^2/R^m.val)
    have hRow (i : I m) :
        (∑' K, ‖nativePositionUnaryContactRowT labels D g j L l U i K‖ₑ) ≤
          C * price m i (U m i) := by
      obtain ⟨hU', _, _, _⟩ := hProper chart g j hz hL κ hκ (hcap.trans (min_le_left _ _)) m
        (labels.even m i) (labels.colors m i) (labels.directions m i) (hDirs m i) (U m i) (U m i)
        (d m) ζ a A ha hA hUnaryReserve ((le_max_left _ _).trans hGram) (hU m i) (hU m i) l
      let f := labels.degree m i
      let k := ordinaryJetOrder (labels.directions m i)
      have hFactor :
          ENNReal.ofReal (R^2/R^m.val) * ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(k+m.val)/R^2) =
            ENNReal.ofReal ((Real.sqrt R)^f * R^k) * ENNReal.ofReal (A^f) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [pow_add]
        field_simp
      have hPrice (Y : VectorMeasure ((Fin (labels.degree m i) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :
          cost * (spatial m i Y * ‖(d m)^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^k) *
            ENNReal.ofReal ((16*Γp/A^2)*A^f)) = C * price m i Y := by
        change _ = (cost * ENNReal.ofReal (16*Γp/A^2) * ENNReal.ofReal (R^2/R^m.val)) *
          (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(k+m.val)/R^2) * spatial m i ((d m)^(f/2) • Y))
        have hSmul : spatial m i ((d m)^(f/2) • Y) = ‖(d m)^(f/2)‖ₑ * spatial m i Y := by
          unfold spatial
          rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
            ← enorm_eq_nnnorm]
        rw [hSmul, ENNReal.ofReal_mul (q := A^f) (show 0 ≤ 16*Γp/A^2 by positivity)]
        conv_rhs =>
          rw [show (cost * ENNReal.ofReal (16*Γp/A^2) * ENNReal.ofReal (R^2/R^m.val)) *
              (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(k+m.val)/R^2) *
                (‖(d m)^(f/2)‖ₑ * spatial m i Y)) =
              (cost * ENNReal.ofReal (16*Γp/A^2)) *
                ((ENNReal.ofReal (R^2/R^m.val) *
                  ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(k+m.val)/R^2)) *
                  (‖(d m)^(f/2)‖ₑ * spatial m i Y)) by ac_rfl, hFactor]
        ac_rfl
      exact hU'.trans_eq (hPrice _)
    have hC : C < ⊤ := by
      unfold C cost
      finiteness
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    refine ((ENNReal.tsum_le_tsum fun i => enorm_tsum_le_tsum_enorm.trans (hRow i)).trans_lt ?_).ne
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hC (hE m)
  -- summability over tuples at each order
  have hTuples (l : NativePositionLocalLabel m) (r' : ℕ) :
      Summable fun p : NativePositionShellTuple I m r' =>
        ∑' K, nativePositionConnectedContactRowT labels D g j L l U p K := by
    cases r' with
    | zero =>
      simp_rw [nativePositionConnectedContactRowT_order_zero labels D g j L l U]
      rw [← (nativePositionRootedTupleEquiv (I := I) m 0).summable_iff]
      have hProd := (Equiv.prodUnique (I m) (Fin 0 → I 0)).summable_iff.mpr (hUnary l)
      exact hProd
    | succ n =>
      apply Summable.of_norm
      apply tsum_enorm_ne_top_iff_summable_norm.mp
      refine (lt_of_le_of_lt ?_ (hAbs l)).ne
      refine le_trans ?_ (ENNReal.le_tsum n)
      rw [← (nativePositionRootedTupleEquiv (I := I) m (n+1)).tsum_eq, ENNReal.tsum_prod']
      exact ENNReal.tsum_le_tsum fun h => ENNReal.tsum_le_tsum fun q => enorm_tsum_le_tsum_enorm
  -- summability over orders
  have hOrdersAll (l : NativePositionLocalLabel m) :
      Summable fun r' : ℕ => ∑' p : NativePositionShellTuple I m r', ∑' K,
        nativePositionConnectedContactRowT labels D g j L l U p K :=
    (summable_nat_add_iff 1).mp (hOrders l)
  exact ⟨nativePositionShellTaylorContacts_atomRead_of_summable labels geometry c L (T L) R
    (inv_pos.mpr (pow_pos zero_lt_two _)) α u hNeutral (nativeDivisor D g j)
    (nativeDivisor D g (j+1)) U m hRaw hCarry hOrdersAll hTuples,
    nativePositionShellContactReadT_summable_of_summable labels geometry c L (T L) R
    (inv_pos.mpr (pow_pos zero_lt_two _)) α u hNeutral (nativeDivisor D g j)
    (nativeDivisor D g (j+1)) U m hRaw hCarry hOrdersAll hTuples⟩

end TiltedIsing.Impl.Reference.Packet7R1
