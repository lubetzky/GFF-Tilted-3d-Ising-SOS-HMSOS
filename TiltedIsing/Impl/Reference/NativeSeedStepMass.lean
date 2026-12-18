-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSeedProbeMass
public import TiltedIsing.Impl.Reference.PositionShellConnectedMass
public import TiltedIsing.Impl.Reference.PositionShellContactDecomposition
public import TiltedIsing.Impl.Reference.PositionTorusDiracTrim
import TiltedIsing.Impl.Reference.PositionTorusHistoryTelescope
import TiltedIsing.Impl.Reference.PositionContactVariation
import TiltedIsing.Impl.Reference.LabelledContacts
import Mathlib.Tactic

/-! # The rows of a shell step on a sector of pair atoms

Let every incoming label of a sector `m` be a relevant two-field atom `dirac 0 (c h)`, and let
the scaled period exceed one. Then in the torus shell:

* the carried rows of the sector vanish and it has no unary Wick row, so the carry and Wick
  rows of the sector have total mass at most the rooted connected tuple series
  (`nativePositionShellRowsT_noncontact_mass_le_of_atoms`), which is `O(θ B E)` by
  `selectedPositionTorusConnectedSeries_mass_of_activity`;
* if the atoms have the ordered pair colors of one chirality, the carried contacts vanish at
  every other local label (`nativePositionContactAmplitude_pairColors_eq_zero`), and the Taylor
  contact at such a label is the positive-order connected contact series
  (`nativePositionShellTaylorContacts_eq_connected_of_atoms`);
* the connected contact series is bounded by `40 C θ B E`
  (`selectedPositionTorusConnectedTaylorContacts_enorm_le_of_activity`, the difference
  bound against the zero family). -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-! ### Contacts of an ordered pair atom -/

/-- The quadratic sign of an ordered pair word vanishes at every other canonical label: the
reversed word has reversed color order. -/
theorem nativePositionQuadraticContactSign_pairColors_eq_zero (χ : Bool)
    {γ : Fin 2 → Bool × Bool} (hγ : γ ≠ nativePositionLocalPairColors χ)
    (dirs store : Fin 2 → List (Fin 2)) :
    nativePositionQuadraticContactSign (nativePositionLocalPairColors χ) γ dirs store = 0 := by
  unfold nativePositionQuadraticContactSign
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h2.symm hγ
  · exfalso
    apply h1
    left
    rw [← h3]
    cases χ <;> simp [nativePositionLocalPairColors, nativePositionLocalColorIndex,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  · rfl

/-- **Carried contacts of a pair atom.** A two-field marked word with the ordered pair colors
of one chirality contributes no contact at any other marked local label. -/
theorem nativePositionContactAmplitude_pairColors_eq_zero {dirs : Fin 2 → List (Fin 2)}
    (trim : NativePositionTrim 2 (1 : Fin 2).val dirs) (geometry : NativePositionTrimGeometry)
    (χ : Bool) (ζ : ℂ) (U : VectorMeasure ((Fin 2 ⊕ Fin (1 : Fin 2).val) → ℝ × ℝ) ℂ)
    (l : NativePositionLocalLabel 1)
    (hl : (l : Fin 2 → Bool × Bool) ≠ nativePositionLocalPairColors χ) :
    nativePositionContactAmplitude trim geometry (nativePositionLocalPairColors χ) ζ U l = 0 := by
  classical
  unfold nativePositionContactAmplitude
  dsimp only
  split_ifs with h h₂
  · rw [List.sum_eq_zero, mul_zero]
    intro x hx
    obtain ⟨⟨d, b⟩, -, rfl⟩ := List.mem_map.mp hx
    dsimp only
    have hβ : (nativePositionLocalPairColors χ ∘ Fin.cast (rfl : (2 : ℕ) = 2).symm) =
        nativePositionLocalPairColors χ := by
      funext k; rfl
    have hγ : ((fun k : Fin 2 => nativePositionLocalWordLabels.colors 1 l (Fin.cast h k)) ∘
        Fin.cast (rfl : (2 : ℕ) = 2).symm) = l := by
      funext k; rfl
    rw [hβ, hγ, nativePositionQuadraticContactSign_pairColors_eq_zero χ hl, zero_mul]
  all_goals first | rfl | (exfalso; omega)

/-! ### The zero family has zero connected contacts -/

/-- A retained-subset torus coefficient of the zero input is zero. -/
theorem NativePositionRetainedSubset.coefficientT_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keepSource : Fin m → Σ i, Fin (src i))
    (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) :
    K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource (fun _ => 0)
      inputScale orderFactor = 0 := by
  classical
  have (i : Fin (r+1)) :
      IsFiniteMeasure (0 : VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ).variation := by
    rw [VectorMeasure.variation_zero]; infer_instance
  have h := K.coefficientT_sub_eq_sum D g j hL root dirs keepSource (fun _ => 0) (fun _ => 0)
    inputScale orderFactor
  simp only [sub_self, ite_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  set x := K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource
    (fun _ => 0) inputScale orderFactor
  have h' : ((r+1 : ℕ) : ℂ) • x = 0 := by rw [Nat.cast_smul_eq_nsmul ℂ, ← h]
  have hne : ((r+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  calc x = ((r+1 : ℕ) : ℂ)⁻¹ • (((r+1 : ℕ) : ℂ) • x) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = 0 := by rw [h', smul_zero]

/-- A torus contact amplitude of the zero measure is zero. -/
theorem nativePositionContactAmplitudeT_zero
    {f : ℕ} {m : Fin 2} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m.val dirs) (T R : ℝ)
    [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (β : Fin f → Bool × Bool) (ζ : ℂ) (l : NativePositionLocalLabel m) :
    nativePositionContactAmplitude trim (nativePositionTrimGeometryT T R hR) β ζ 0 l = 0 := by
  have h := nativePositionContactAmplitudeT_enorm_le trim T 1 R hR one_pos β ζ 0 l
  rw [VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero, nonpos_iff_eq_zero,
    enorm_eq_zero] at h
  exact h

/-- The connected contact row of the zero family is zero. -/
theorem nativePositionConnectedContactRowT_zero
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    {m : Fin 2} (l : NativePositionLocalLabel m) {r : ℕ} (p : NativePositionShellTuple I m r)
    (K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i)) // 0 < K.pairs}) :
    nativePositionConnectedContactRowT labels D g j L l (0 : NativePositionWords labels) p K = 0 := by
  have : Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius D / 2) * L)) :=
    ⟨by have := (Fact.out : 0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L)); nlinarith⟩
  unfold nativePositionConnectedContactRowT
  dsimp only
  have h0 : (fun i => (0 : NativePositionWords labels) _ (p i)) = fun _ => 0 := rfl
  rw [h0, K.val.coefficientT_zero D g j hL]
  exact nativePositionContactAmplitudeT_zero _ _ _ _ _ _ _

/-! ### Carry and Wick rows of an atom sector -/

/-- **The non-contact rows of an atom sector.** If every incoming label of the sector `m` is a
relevant two-field atom and the scaled period exceeds one, the carried rows vanish and there is
no unary Wick row, so the carry and Wick rows have total mass at most the rooted connected
tuple series. -/
theorem nativePositionShellRowsT_noncontact_mass_le_of_atoms
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
    (hRT : 1 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))
    (U : NativePositionWords labels) (amplitude : ∀ m, C m → ℂ) (m : Fin 2)
    (hdeg : ∀ h : I m, labels.degree m h = 2)
    (hRel : ∀ h : I m, ¬ NativePositionIrrelevantLabel labels m h)
    (c : I m → ℂ) (hU : ∀ h, U m h = VectorMeasure.dirac 0 (c h)) :
    let R := ((2 : ℝ)^j)⁻¹/2
    let T := (packet7InitialRadius D/2)*L
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsT labels contacts D g j L U amplitude
    let mass (l : NativePositionShellLabel labels (C := C) m) :=
      nativeJetMass T κ ρ R R (new.directions m l) (rows m l)
    (∑' i : I m, ∑' b, mass (.carry i b)) +
      (∑' r : ℕ, ∑' p : NativePositionShellTuple I m r,
        ∑' l : NativePositionWickBranch labels m p, mass (.wick r p l.1.val l.1.property l.2)) ≤
      ∑' n : ℕ, ∑' h : I m, ∑' p : Fin (n+1) → I 0,
        nativePositionTorusConnectedTupleMass labels D g j L κ ρ U
          (nativePositionRootedTuple h p) := by
  intro R T new rows mass
  have hCarry : (∑' i : I m, ∑' b, mass (.carry i b)) = 0 := by
    refine ENNReal.tsum_eq_zero.mpr fun i => ENNReal.tsum_eq_zero.mpr fun b => ?_
    change nativeJetMass T κ ρ R R _ (rows m (.carry i b)) = 0
    rw [show rows m (.carry i b) = 0 from
      nativePositionShellRowsT_carry_dirac_eq_zero labels contacts D g j L hRT U amplitude m i
        (hRel i) (c i) (hU i) b]
    simp [nativeJetMass, VectorMeasure.variation_zero]
  have hUnary : (∑' p : NativePositionShellTuple I m 0,
      ∑' l : NativePositionWickBranch labels m p,
        mass (.wick 0 p l.1.val l.1.property l.2)) = 0 := by
    refine ENNReal.tsum_eq_zero.mpr fun p => ENNReal.tsum_eq_zero.mpr fun l => ?_
    exact absurd l.1.property
      (nativePositionUnaryTuple_not_contracted_of_degree_two labels p (hdeg (p 0)) l.1.val)
  rw [hCarry, zero_add, tsum_eq_zero_add' ENNReal.summable, hUnary, zero_add]
  exact nativePositionShellRowsT_connected_mass_le labels contacts D g j L κ ρ U amplitude m

/-! ### Taylor contacts of an atom sector -/

/-- **The Taylor contact at a label free of carried contacts.** If every incoming label of the
sector has two fields, there is no proper unary contact; if moreover no carried atom contributes
at the label `l`, the Taylor contact at `l` is the positive-order connected contact series. -/
theorem nativePositionShellTaylorContacts_eq_connected_of_atoms
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    {m : Fin 2} (l : NativePositionLocalLabel m) (Y : NativePositionWords labels)
    (hdeg : ∀ h : I m, labels.degree m h = 2) :
    let T := (packet7InitialRadius D / 2) * L
    let R := ((2 : ℝ)^j)⁻¹
    let geom := nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))
    let ζ := if m = 0 then nativeDivisor D g (j+1) else 1
    let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    let contracted (r : ℕ) := ∑' p : NativePositionShellTuple I m r, ∑' K,
      nativePositionConnectedContactRowT labels D g j L l Y p K
    (∀ h : I m, nativePositionContactAmplitude (nativePositionCarryTrim labels h)
        geom (labels.colors m h) ζ (d ^ (labels.degree m h/2) • Y m h) l = 0) →
    Summable (fun n : ℕ => contracted (n+1)) →
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L) geom
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) Y m l = ∑' n : ℕ, contracted (n+1) := by
  intro T R geom ζ d contracted hCarry hSummable
  rw [nativePositionShellTaylorContacts_eq_of_summable labels D g j L l Y hSummable]
  have h2 : (∑' i : I m, ∑' K, nativePositionUnaryContactRowT labels D g j L l Y i K) = 0 := by
    refine (tsum_congr fun i => ?_).trans tsum_zero
    have : IsEmpty (NativePositionProperUnarySubset (labels.colors m i)) :=
      ⟨fun K => by
        have h := K.val.pairs_eq_zero_of_sum_eq_two (by simp [hdeg i])
        exact absurd K.property (by rw [h]; exact lt_irrefl 0)⟩
    exact tsum_empty
  rw [h2]
  simp only [geom, T, R, ζ, d] at hCarry
  simp only [hCarry, tsum_zero, zero_add]
  rfl

/-- **Absolute bound on the connected contacts.** The difference bound against the zero
family: the positive-order connected Taylor contact at any label is at most
`40 C θ (marked activity) (ordinary activity)`. -/
theorem selectedPositionTorusConnectedTaylorContacts_enorm_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let T (L : ℝ) := (packet7InitialRadius D/2)*L
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ {L : ℝ}, 0 < L →
        ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
          (κ : ℝ), 0 < κ → κ ≤ κ₀ →
        ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
          (U : NativePositionWords labels),
          (∀ m l k, (labels.directions m l k).length ≤ 2) →
        ∀ (m : Fin 2) (l : NativePositionLocalLabel m) (a A : ℝ), 0 < a →
        let d (a : Fin 2) := if a = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
        let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
        a + 4 * Real.sqrt Γ ≤ A →
        let spatial (n : Fin 2) (l : I n)
            (μ : VectorMeasure ((Fin (labels.degree n l) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l) ∂μ.variation
        (∀ n l, spatial n l (U n l) < ⊤) →
        let e (n : Fin 2) (l : I n) :=
          ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
            R^(ordinaryJetOrder (labels.directions n l) + n.val) / R^2) *
              spatial n l (d n ^ (labels.degree n l/2) • U n l)
        ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 →
        (∑' l, e 0 l) < ⊤ → (∑' h, e m h) < ⊤ →
        let C := (max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
          ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)) *
            ENNReal.ofReal (R^2/R^m.val)
        let row := nativePositionConnectedContactRowT labels D g j L l
        Summable (fun n : ℕ => ∑' p : NativePositionShellTuple I m (n+1), ∑' K, row U p K) ∧
        ‖∑' n : ℕ, ∑' p : NativePositionShellTuple I m (n+1), ∑' K, row U p K‖ₑ ≤
          40 * C * ENNReal.ofReal θ * (∑' h, e m h) * (∑' l, e 0 l) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hDiff⟩ :=
    selectedPositionTorusConnectedTaylorContacts_difference_enorm_le_of_activity P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap I labels U hDirs m l a A ha d ζ hReserve
    spatial hU e hsmall hOrd hMarked C row
  have h0 : ∀ n l, spatial n l ((0 : NativePositionWords labels) n l) < ⊤ := by
    intro n l
    simp [spatial, VectorMeasure.variation_zero]
  obtain ⟨hS, -, hB⟩ := hDiff i g j hz hL κ hκ hcap labels U 0 hDirs m l a A ha hReserve hU h0
    (by simp only [Pi.zero_apply, smul_zero, VectorMeasure.variation_zero,
          lintegral_zero_measure, mul_zero, zero_le, max_eq_left]
        exact hsmall)
    (by simp only [Pi.zero_apply, smul_zero, VectorMeasure.variation_zero,
          lintegral_zero_measure, mul_zero, zero_le, max_eq_left]
        exact hOrd)
    (by simp only [Pi.zero_apply, smul_zero, VectorMeasure.variation_zero,
          lintegral_zero_measure, mul_zero, zero_le, max_eq_left]
        exact hMarked)
  simp only [nativePositionConnectedContactRowT_zero labels (packet7C3SelectedChart P i) g j hL,
    tsum_zero, sub_zero, Pi.zero_apply, smul_zero, VectorMeasure.variation_zero,
    lintegral_zero_measure, mul_zero, zero_le, max_eq_left] at hB
  refine ⟨hS, hB.trans (le_of_eq ?_)⟩
  simp only [C, e, spatial, ζ, d, R, T, D]
  ring

/-! ### The other rows of an atom sector -/

open Classical in
/-- **The other rows of a marked atom sector.** Let every marked incoming label be a relevant
two-field atom whose carried contacts vanish away from one local label `l₀` (for an ordered
pair atom this is `nativePositionContactAmplitude_pairColors_eq_zero`), and let the scaled
period exceed one. Then all marked rows of the native torus shell with contacts other than the
contact row `l₀` (carried rows, Wick rows, and the remaining contact rows) have total mass at most
`(64 C₁ + 40 C₂ W) θ B E`, where `B` is the marked and `E` the ordinary incoming activity. -/
theorem selectedPositionTorusAtomSector_otherRows_mass_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let T (L : ℝ) := (packet7InitialRadius D/2)*L
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ {L : ℝ}, 0 < L →
        ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)],
        1 < R * T L →
        ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
        ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
          (U : NativePositionWords labels),
          (∀ m l k, (labels.directions m l k).length ≤ 2) →
          (∀ h : I 1, labels.degree 1 h = 2) →
          (∀ h : I 1, ¬ NativePositionIrrelevantLabel labels 1 h) →
        ∀ (c : I 1 → ℂ), (∀ h, U 1 h = VectorMeasure.dirac 0 (c h)) →
        ∀ (l₀ : NativePositionLocalLabel 1),
          (∀ (h : I 1) (l : NativePositionLocalLabel 1), l ≠ l₀ →
            nativePositionContactAmplitude (nativePositionCarryTrim labels h)
              (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
              (labels.colors 1 h) 1
              ((nativeDivisor D g j)⁻¹ ^ (labels.degree 1 h/2) • U 1 h) l = 0) →
        ∀ (ρ A : ℝ), 0 < ρ → ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ A →
        (∀ n l, (∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
          ∂(U n l).variation) < ⊤) →
        let d (a : Fin 2) := if a = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
        let e (n : Fin 2) (l : I n) :=
          ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
            R^(ordinaryJetOrder (labels.directions n l) + n.val) / R^2) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
            ∂((d n ^ (labels.degree n l/2)) • U n l).variation
        ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 →
        (∑' l, e 0 l) < ⊤ → (∑' h, e 1 h) < ⊤ →
        let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
        let rows := nativePositionShellRowsT_withContacts labels D g j L U
        let mass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
          nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions 1 l) (rows 1 l)
        let a := ρ * Real.sqrt (1/2)
        let C₁ := ENNReal.ofReal (nativePositionTorusTrimCost κ)
        let C₂ := 24 * (1 + 2 * ENNReal.ofReal (1/R)) *
          ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹) *
          ENNReal.ofReal (R^2/R)
        let w (l : NativePositionLocalLabel 1) :=
          ENNReal.ofReal (ρ^(nativePositionLocalWordLabels.degree 1 l) *
            (Real.sqrt (R/2))^(nativePositionLocalWordLabels.degree 1 l) *
            (R/2)^(ordinaryJetOrder (nativePositionLocalWordLabels.directions 1 l) +
              (1 : Fin 2).val) / (R/2)^2)
        (∑' i : I 1, ∑' b, mass (.carry i b)) +
          (∑' r : ℕ, ∑' p : NativePositionShellTuple I 1 r,
            ∑' l : NativePositionWickBranch labels 1 p,
              mass (.wick r p l.1.val l.1.property l.2)) +
          (∑' l : NativePositionLocalLabel 1, if l = l₀ then 0 else mass (.contact l)) ≤
          (64 * C₁ + 40 * C₂ * ∑' l, w l) * ENNReal.ofReal θ * (∑' h, e 1 h) *
            (∑' l, e 0 l) := by
  classical
  obtain ⟨θ₁, Γ₁, κ₁, hθ₁, hΓ₁, hκ₁, hSer⟩ := selectedPositionTorusConnectedSeries_mass_of_activity P
  obtain ⟨θ₂, Γ₂, κ₂, hθ₂, hΓ₂, hκ₂, hCon⟩ :=
    selectedPositionTorusConnectedTaylorContacts_enorm_le_of_activity P
  refine ⟨max θ₁ θ₂, max Γ₁ Γ₂, min κ₁ κ₂, lt_max_of_lt_left hθ₁, le_max_of_le_left hΓ₁,
    lt_min hκ₁ hκ₂, ?_⟩
  intro i g j D R T hz L hL _ _ _ hRT κ hκ hcap I labels U hDirs hdeg hRel c hU l₀ hCarry ρ A hρ
    hReserve hWin d e hsmall hOrd hMarked new rows mass a C₁ C₂ w
  have hθ1 : ENNReal.ofReal θ₁ ≤ ENNReal.ofReal (max θ₁ θ₂) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hθ2 : ENNReal.ofReal θ₂ ≤ ENNReal.ofReal (max θ₁ θ₂) :=
    ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hΓ1 : Real.sqrt Γ₁ ≤ Real.sqrt (max Γ₁ Γ₂) := Real.sqrt_le_sqrt (le_max_left _ _)
  have hΓ2 : Real.sqrt Γ₂ ≤ Real.sqrt (max Γ₁ Γ₂) := Real.sqrt_le_sqrt (le_max_right _ _)
  have hne : ¬ (1 : Fin 2) = 0 := by decide
  -- carried and Wick rows
  have hNon : (∑' i : I 1, ∑' b, mass (.carry i b)) +
      (∑' r : ℕ, ∑' p : NativePositionShellTuple I 1 r,
        ∑' l : NativePositionWickBranch labels 1 p,
          mass (.wick r p l.1.val l.1.property l.2)) ≤
      ∑' n : ℕ, ∑' h : I 1, ∑' p : Fin (n+1) → I 0,
        nativePositionTorusConnectedTupleMass labels D g j L κ ρ U
          (nativePositionRootedTuple h p) :=
    nativePositionShellRowsT_noncontact_mass_le_of_atoms labels nativePositionLocalWordLabels
      D g j L κ ρ hRT U
      (fun m l => nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
        (nativePositionTrimGeometryT ((packet7InitialRadius D / 2) * L) ((2 : ℝ)^j)⁻¹
          (inv_pos.mpr (pow_pos zero_lt_two _)))
        (nativeDivisor D g j) (nativeDivisor D g (j+1)) U m l -
          nativePositionKineticContacts D g (j+1) m l) 1 hdeg hRel c hU
  have hSeries := hSer i g j hz hL κ hκ (hcap.trans (min_le_left _ _)) labels U hDirs 1 ρ A hρ.le
    (by simp only [hne, ↓reduceIte, inv_one, norm_one]; linarith) hWin
    ((mul_le_mul_left hθ1 _).trans hsmall)
  -- the contact rows away from `l₀`
  have hContact (l : NativePositionLocalLabel 1) (hl : l ≠ l₀) :
      mass (.contact l) ≤ w l * (40 * C₂ * ENNReal.ofReal θ₂ * (∑' h, e 1 h) * (∑' l, e 0 l)) := by
    obtain ⟨hS, hB⟩ := hCon i g j hz hL κ hκ (hcap.trans (min_le_right _ _)) labels U hDirs 1 l a A
      (by positivity) (by linarith) hWin ((mul_le_mul_left hθ2 _).trans hsmall) hOrd hMarked
    have hamp : rows 1 (.contact l) = VectorMeasure.dirac 0
        (∑' n : ℕ, ∑' p : NativePositionShellTuple I 1 (n+1), ∑' K,
          nativePositionConnectedContactRowT labels D g j L l U p K) := by
      have hk : nativePositionKineticContacts D g (j+1) 1 l = 0 := rfl
      change VectorMeasure.dirac 0 (nativePositionShellTaylorContacts labels
        (nativePositionShellGeometryT D g j L)
        (nativePositionTrimGeometryT ((packet7InitialRadius D / 2) * L) ((2 : ℝ)^j)⁻¹
          (inv_pos.mpr (pow_pos zero_lt_two _)))
        (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 l -
          nativePositionKineticContacts D g (j+1) 1 l) = _
      rw [hk, sub_zero, nativePositionShellTaylorContacts_eq_connected_of_atoms labels D g j L l U
        hdeg (fun h => by simp only [hne, ↓reduceIte]; exact hCarry h l hl) hS]
      rfl
    change nativeJetMass (T L) κ ρ (R/2) (R/2) _ (rows 1 (.contact l)) ≤ _
    rw [hamp, nativeJetMass_dirac_contact ⟨.inr ⟨0, by decide⟩⟩]
    refine mul_le_mul_right (hB.trans (le_of_eq ?_)) _
    congr 4
    simp only [hne, ↓reduceIte, inv_one, one_pow, enorm_one, max_self, one_mul, Fin.val_one, pow_one]
    rfl
  have hContacts : (∑' l : NativePositionLocalLabel 1, if l = l₀ then 0 else mass (.contact l)) ≤
      (∑' l, w l) * (40 * C₂ * ENNReal.ofReal θ₂ * (∑' h, e 1 h) * (∑' l, e 0 l)) := by
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun l => ?_
    split_ifs with hl
    · exact zero_le
    · exact hContact l hl
  calc _ ≤ (64 * C₁ * ENNReal.ofReal θ₁ * (∑' h, e 1 h) * (∑' l, e 0 l)) +
        (∑' l, w l) * (40 * C₂ * ENNReal.ofReal θ₂ * (∑' h, e 1 h) * (∑' l, e 0 l)) :=
        add_le_add (hNon.trans hSeries) hContacts
    _ ≤ (64 * C₁ * ENNReal.ofReal (max θ₁ θ₂) * (∑' h, e 1 h) * (∑' l, e 0 l)) +
        (∑' l, w l) * (40 * C₂ * ENNReal.ofReal (max θ₁ θ₂) * (∑' h, e 1 h) * (∑' l, e 0 l)) := by
        gcongr
    _ = _ := by ring

/-- The labels of a shell sector other than one contact label: their sum splits into the
carried rows, the Wick rows and the remaining contact rows. -/
theorem nativePositionShellLabel_tsum_ne_contact {I C : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) (m : Fin 2) [DecidableEq (C m)] (l₀ : C m)
    (w : NativePositionShellLabel labels (C := C) m → ℝ≥0∞) :
    (∑' l : {l : NativePositionShellLabel labels (C := C) m // l ≠ .contact l₀}, w l) =
      (∑' i : I m, ∑' b, w (.carry i b)) +
        (∑' r : ℕ, ∑' p : NativePositionShellTuple I m r,
          ∑' l : NativePositionWickBranch labels m p, w (.wick r p l.1.val l.1.property l.2)) +
        (∑' i : C m, if i = l₀ then 0 else w (.contact i)) := by
  classical
  rw [show (∑' l : {l : NativePositionShellLabel labels (C := C) m // l ≠ .contact l₀}, w l) =
      ∑' l : ({l | l ≠ .contact l₀} : Set (NativePositionShellLabel labels (C := C) m)), w l from rfl,
    tsum_subtype, nativePositionShellLabel_tsum, add_assoc]
  congr 1
  · refine tsum_congr fun i => tsum_congr fun b => Set.indicator_of_mem ?_ w
    simp
  · congr 1
    · refine tsum_congr fun r => tsum_congr fun p => tsum_congr fun l => Set.indicator_of_mem ?_ w
      simp
    · refine tsum_congr fun i => ?_
      by_cases hi : i = l₀
      · subst hi
        simp only [↓reduceIte]
        exact Set.indicator_of_notMem (by simp) w
      · simp only [hi, ↓reduceIte]
        exact Set.indicator_of_mem (by simpa using hi) w

end TiltedIsing.Impl.Reference.Packet7R1
