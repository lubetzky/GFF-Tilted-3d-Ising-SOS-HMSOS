-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
public import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
public import TiltedIsing.Impl.Reference.PositionShellContacts
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedContactSeries
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedUnaryContact
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
import TiltedIsing.Impl.Reference.PlaneRowsZero
import Mathlib.Tactic

/-! # Signed plane shell contacts at a prescribed ratio -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Reference

/-- The ordinary contact of a single contracted cut, before applying
the outgoing field divisor. The order weight is the logarithm weight. -/
@[expose] noncomputable def nativePositionPlaneOrdinaryCutContact
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geom : NativePositionShellGeometry) (lab : NativePositionLocalLabel 0)
    (Y : NativePositionWords labels) {r : ℕ} (p : Fin (r+1) → I 0)
    (K : NativePositionRetainedSubset (fun k => labels.degree 0 (p k)) (fun k => labels.colors 0 (p k))) : ℂ :=
  let dirs (k : Fin (r+1)) := labels.directions 0 (p k)
  let raw := K.coefficient geom 0 dirs (fun k : Fin 0 => k.elim0)
    (fun k => Y 0 (p k)) (fun _ => 1) (((r+1 : ℕ) : ℂ)⁻¹)
  nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 0))
    nativePositionTrimGeometryP K.colors 1 raw lab

private theorem ordinaryCutSeries_of_sector
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geom : NativePositionShellGeometry) (lab : NativePositionLocalLabel 0)
    (Y : NativePositionWords labels) (d : ℂ) (r : ℕ)
    (sector : Fin (r+1) → Fin 2) (hs : sector = fun _ => 0)
      (keep : Fin 0 → Σ i, Fin (sector i).val) :
      (∑' p : ∀ i, I (sector i),
        ∑' K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
          (fun i => labels.colors _ (p i)) // 0 < K.pairs},
          let dirs := fun i => labels.directions _ (p i)
          let raw := K.val.coefficient geom 0 dirs keep (fun i => Y _ (p i))
            (fun i => if sector i = 0 then 1 else d⁻¹) (((r+1 : ℕ) : ℂ)⁻¹)
          nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 0))
          nativePositionTrimGeometryP K.val.colors 1 raw lab) =
    ∑' p : Fin (r+1) → I 0,
      ∑' K : {K : NativePositionRetainedSubset (fun k => labels.degree 0 (p k))
        (fun k => labels.colors 0 (p k)) // 0 < K.pairs},
        nativePositionPlaneOrdinaryCutContact labels geom lab Y p K.val := by
  subst sector
  have hKeep : keep = (fun k => k.elim0) := Subsingleton.elim _ _
  simp only [hKeep, ite_true, nativePositionPlaneOrdinaryCutContact]

/-- The ordinary plane shell read uses the ordered contracted cuts
and the uncontracted Taylor contacts. -/
theorem nativePositionPlaneOrdinaryShellContact_eq_cutSeries
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geom : NativePositionShellGeometry) (lab : NativePositionLocalLabel 0)
    (Y : NativePositionWords labels) (d : ℂ) :
    nativePositionShellTaylorContacts labels geom nativePositionTrimGeometryP d 1 Y 0 lab =
      (∑' l : I 0, nativePositionContactAmplitude (nativePositionCarryTrim labels l)
        nativePositionTrimGeometryP (labels.colors 0 l) 1 (Y 0 l) lab) +
      ∑' r : ℕ, ∑' p : Fin (r+1) → I 0,
        ∑' K : {K : NativePositionRetainedSubset (fun k => labels.degree 0 (p k))
          (fun k => labels.colors 0 (p k)) // 0 < K.pairs},
          nativePositionPlaneOrdinaryCutContact labels geom lab Y p K.val := by
  unfold nativePositionShellTaylorContacts
  simp only [ite_true, one_pow, one_smul]
  congr 1
  apply tsum_congr
  intro r
  have h := ordinaryCutSeries_of_sector labels geom lab Y d r _ (funext nativePositionTupleSector_zero)
    (nativePositionTupleSource (m := 0) (r := r))
  simp only [NativePositionShellTuple]
  exact h

private theorem planeOrdinaryCutContact_unary
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geom : NativePositionShellGeometry) (lab : NativePositionLocalLabel 0)
    (Y : NativePositionWords labels) (l : I 0)
    (K : NativePositionProperUnarySubset (labels.colors 0 l)) :
    nativePositionPlaneOrdinaryCutContact labels geom lab Y (fun _ => l) K.val =
      nativePositionContactAmplitude
        (K.val.trim (fun _ => labels.directions 0 l) (nativePositionSourceDegree_le 0))
        nativePositionTrimGeometryP K.val.colors 1
        (K.val.coefficient geom 0 (fun _ => labels.directions 0 l)
          (fun k : Fin 0 => ⟨0,k⟩) (fun _ => Y 0 l) (fun _ => 1) 1) lab := by
  unfold nativePositionPlaneOrdinaryCutContact
  have hKeep : (fun k : Fin 0 => (k.elim0 : Σ _ : Fin 1, Fin 0)) = (fun k => ⟨0,k⟩) :=
    Subsingleton.elim _ _
  simp only [hKeep, Nat.zero_add, Nat.cast_one, inv_one]

/-- The absolute price of the contracted contact difference combines
the one-pair reserve and the connected series on the actual cut labels. -/
theorem selectedPositionPlaneOrdinaryCutContact_differenceMassAtRatio_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U V : NativePositionWords labels),
      (∀ l k, (labels.directions 0 l k).length ≤ 2) →
      (∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U 0 l).variation) < ⊤) →
      (∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V 0 l).variation) < ⊤) →
      ∀ lab : NativePositionLocalLabel 0,
        lab = .inr nativePositionLocalQuarticColors ∨ nativePositionLocalWordLabels.degree 0 lab = 2 →
      let mass (Y : NativePositionWords labels) (l : I 0) :=
        nativePositionPlaneLabelMass κ ρ R (labels.directions 0 l) (Y 0 l)
      let E := ∑' l, max (mass U l) (mass V l)
      let Δ := ∑' l, mass (U-V) l
      ENNReal.ofReal θ * E ≤ 1/2 →
      (∑' r : ℕ, ∑' p : Fin (r+1) → I 0,
        ∑' K : {K : NativePositionRetainedSubset (fun k => labels.degree 0 (p k))
          (fun k => labels.colors 0 (p k)) // 0 < K.pairs},
          ‖nativePositionPlaneOrdinaryCutContact labels (nativePositionShellGeometryPAtRatio D j z) lab U p K.val -
           nativePositionPlaneOrdinaryCutContact labels (nativePositionShellGeometryPAtRatio D j z) lab V p K.val‖ₑ) ≤
        (24 * ENNReal.ofReal (((ρ/2)^4)⁻¹) + 72 * ENNReal.ofReal (((ρ/2)^2)⁻¹)) *
          (5 * ENNReal.ofReal (16*Γ/ρ^2) + 560 * ENNReal.ofReal θ * E) * Δ := by
  classical
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hConn⟩ :=
    selectedPositionPlaneOrdinaryConnectedContactSeries_differenceAtRatio_le P
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ :=
    selectedPositionPlaneProperUnary_contactDifferenceAtRatio_le P
  let Γ := max Γc Γu
  refine ⟨θ, Γ, min κc κu, hθ, hΓc.trans (le_max_left ..), lt_min hκc hκu, ?_⟩
  intro i g j z D R hg hz κ ρ hκ hCap hρΓ I labels U V hDirs hU hV lab hLab mass E Δ hSmall
  have hΓ : 1 ≤ Γ := hΓc.trans (le_max_left ..)
  have hρ : 0 < ρ :=
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  have hSq : Γu ≤ (ρ/4)^2 := by
    refine (le_max_right Γc Γu).trans ?_
    change Γ ≤ (ρ/4)^2
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    linarith [Real.sqrt_nonneg Γ]
  have hConnReserve : ρ/2 + 4*Real.sqrt Γc ≤ ρ := by
    linarith [Real.sqrt_le_sqrt (le_max_left Γc Γu), Real.sqrt_nonneg Γ]
  let geom := nativePositionShellGeometryPAtRatio D j z
  let C := 24 * ENNReal.ofReal (((ρ/2)^4)⁻¹) + 72 * ENNReal.ofReal (((ρ/2)^2)⁻¹)
  let part (r : ℕ) := ∑' p : Fin (r+1) → I 0,
    ∑' K : {K : NativePositionRetainedSubset (fun k => labels.degree 0 (p k))
      (fun k => labels.colors 0 (p k)) // 0 < K.pairs},
      ‖nativePositionPlaneOrdinaryCutContact labels geom lab U p K.val -
       nativePositionPlaneOrdinaryCutContact labels geom lab V p K.val‖ₑ
  have hZero : part 0 ≤ C * (5 * ENNReal.ofReal (16*Γ/ρ^2)) * Δ := by
    unfold part
    dsimp only [Δ]
    rw [← (Equiv.funUnique (Fin 1) (I 0)).symm.tsum_eq, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro l
    let hFinite (Y : NativePositionWords labels)
        (hY : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(Y 0 l).variation) < ⊤) :
        IsFiniteMeasure (Y 0 l).variation := by
      let : Nonempty (Fin (labels.degree 0 l) ⊕ Fin (0 : Fin 2).val) := ⟨.inl ⟨0,labels.positive 0 l⟩⟩
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le _).trans_lt (hY l)
    let : IsFiniteMeasure (U 0 l).variation := hFinite U hU
    let : IsFiniteMeasure (V 0 l).variation := hFinite V hV
    have hu := hUnary i g j z hg hz κ hκ (hCap.trans (min_le_right ..))
      (labels.even 0 l) (labels.positive 0 l) (labels.colors 0 l) (labels.directions 0 l) (hDirs l)
      (U 0 l) (V 0 l) (ρ/2) ρ (half_pos hρ) hρ (by linarith) hSq (hU l) (hV l) lab hLab
    have hu' :
        (∑' K : NativePositionProperUnarySubset (labels.colors 0 l),
          ‖nativePositionPlaneOrdinaryCutContact labels geom lab U (fun _ => l) K.val -
           nativePositionPlaneOrdinaryCutContact labels geom lab V (fun _ => l) K.val‖ₑ) ≤
        5 * C * ENNReal.ofReal (16*Γu/ρ^2) * mass (U-V) l := by
      simpa only [geom, C, mass, planeOrdinaryCutContact_unary,
        nativePositionPlaneLabelMass, Fin.val_zero, add_zero, Pi.sub_apply, Nat.reduceAdd] using hu
    refine hu'.trans ?_
    have hFactor : ENNReal.ofReal (16*Γu/ρ^2) ≤ ENNReal.ofReal (16*Γ/ρ^2) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right Γc Γu) (by norm_num)) (sq_nonneg _))
    calc
      _ ≤ 5 * C * ENNReal.ofReal (16*Γ/ρ^2) * mass (U-V) l :=
        mul_le_mul' (mul_le_mul' le_rfl hFactor) le_rfl
      _ = _ := by ac_rfl
  have hPos : (∑' n : ℕ, part (n+1)) ≤ C * (560 * ENNReal.ofReal θ * E) * Δ := by
    have hc := hConn i g j z hg hz κ hκ (hCap.trans (min_le_left ..))
      (labels.degree 0) (labels.colors 0) (labels.directions 0) hDirs (labels.positive 0)
      (U 0) (V 0) (ρ/2) ρ (half_pos hρ) hConnReserve hU hV lab hLab
    have he : ENNReal.ofReal θ * E ≤ 1/2 := hSmall
    simp only [E, mass, nativePositionPlaneLabelMass, Fin.val_zero, add_zero] at he
    refine (le_trans ?_ (hc he)).trans ?_
    · refine ENNReal.tsum_le_tsum fun n => ?_
      let e : I 0 × (Fin (n+1) → I 0) ≃ (Fin (n+2) → I 0) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun p => (p 0, fun k => p k.succ)
          left_inv := fun p => by simp
          right_inv := Fin.cons_self_tail }
      unfold part
      rw [← e.tsum_eq, ENNReal.tsum_prod']
      refine ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun p => ?_
      let q : Fin (n+2) → I 0 := Fin.cons l p
      let cost (K : NativePositionRetainedSubset (fun k => labels.degree 0 (q k))
          (fun k => labels.colors 0 (q k))) :=
        ‖nativePositionPlaneOrdinaryCutContact labels geom lab U q K -
          nativePositionPlaneOrdinaryCutContact labels geom lab V q K‖ₑ
      change (∑' K : {K // 0 < (K : NativePositionRetainedSubset _ _).pairs}, cost K.val) ≤
        ∑' K, cost K
      exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective cost
    · change 560 * C * ENNReal.ofReal θ * E * Δ ≤ C * (560 * ENNReal.ofReal θ * E) * Δ
      exact le_of_eq (by ac_rfl)
  change (∑' r, part r) ≤ _
  rw [tsum_eq_zero_add' ENNReal.summable]
  refine (add_le_add hZero hPos).trans_eq ?_
  rw [← add_mul, ← mul_add]

private theorem planeContactAmplitude_zero
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f 0 dirs)
    (β : Fin f → Bool × Bool) (lab : NativePositionLocalLabel 0) :
    nativePositionContactAmplitude tr nativePositionTrimGeometryP β 1 0 lab = 0 := by
  by_cases h : f = nativePositionLocalWordLabels.degree 0 lab
  · unfold nativePositionContactAmplitude
    dsimp only
    rw [dite_eq_left h]
    cases tr with
    | keep => simp [NativePositionTrim.contactAmplitudes]
    | quadratic hf _ _ =>
      cases hf
      simp [NativePositionTrim.contactAmplitudes, nativePositionQuadraticContact,
        nativePositionQuadraticSlopeContact, nativePositionTrimGeometryP]
    | slope hf _ _ =>
      cases hf
      simp [NativePositionTrim.contactAmplitudes, nativePositionQuadraticContact, nativePositionTrimGeometryP]
    | quartic => simp [NativePositionTrim.contactAmplitudes, nativePositionTrimFirstContact, nativePositionTrimGeometryP]
    | marked => simp [NativePositionTrim.contactAmplitudes, nativePositionTrimFirstContact, nativePositionTrimGeometryP]
  · simp only [nativePositionContactAmplitude, dite_eq_right h]

private theorem planeOrdinaryCutContact_zero
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geom : NativePositionShellGeometry) (lab : NativePositionLocalLabel 0)
    {r : ℕ} (p : Fin (r+1) → I 0)
    (K : NativePositionRetainedSubset (fun k => labels.degree 0 (p k)) (fun k => labels.colors 0 (p k))) :
    nativePositionPlaneOrdinaryCutContact labels geom lab 0 p K = 0 := by
  classical
  have hRaw : K.coefficient geom 0 (fun k => labels.directions 0 (p k)) (fun k : Fin 0 => k.elim0)
      (fun k => (0 : NativePositionWords labels) 0 (p k)) (fun _ => 1)
      (((r+1 : ℕ) : ℂ)⁻¹) = 0 := by
    unfold NativePositionRetainedSubset.coefficient
    apply Finset.sum_eq_zero
    intro H _
    unfold nativePositionPlacedHistoryRow nativePositionConnectedHistoryRow
    rw [referenceUV_coefficientProduct_eq_zero_of_exists _ 0 rfl, pinnedHistoryPushforward_zero]
  unfold nativePositionPlaneOrdinaryCutContact
  dsimp only
  rw [hRaw]
  exact planeContactAmplitude_zero _ _ _

private theorem ordinaryShellContact_sub_le_of_cutSum
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geom : NativePositionShellGeometry) (lab : NativePositionLocalLabel 0)
    (U V : NativePositionWords labels) (d : ℂ) :
    let K (r : ℕ) (p : Fin (r+1) → I 0) :=
      {K : NativePositionRetainedSubset (fun k => labels.degree 0 (p k))
        (fun k => labels.colors 0 (p k)) // 0 < K.pairs}
    let read (Y : NativePositionWords labels) (r : ℕ) (p : Fin (r+1) → I 0) (k : K r p) :=
      nativePositionPlaneOrdinaryCutContact labels geom lab Y p k.val
    let carry (Y : NativePositionWords labels) :=
      ∑' l : I 0, nativePositionContactAmplitude (nativePositionCarryTrim labels l)
        nativePositionTrimGeometryP (labels.colors 0 l) 1 (Y 0 l) lab
    (∑' r, ∑' p, ∑' k, ‖read U r p k‖ₑ) < ⊤ →
    (∑' r, ∑' p, ∑' k, ‖read V r p k‖ₑ) < ⊤ →
    carry U = carry V →
    ‖nativePositionShellTaylorContacts labels geom nativePositionTrimGeometryP d 1 U 0 lab -
      nativePositionShellTaylorContacts labels geom nativePositionTrimGeometryP d 1 V 0 lab‖ₑ ≤
      ∑' r, ∑' p, ∑' k, ‖read U r p k - read V r p k‖ₑ := by
  intro K read carry hU hV hCarry
  let Index := Σ r : ℕ, Σ p : Fin (r+1) → I 0, K r p
  let flatten (Y : NativePositionWords labels) (x : Index) := read Y x.1 x.2.1 x.2.2
  have hSum (Y : NativePositionWords labels) (hY : (∑' r, ∑' p, ∑' k, ‖read Y r p k‖ₑ) < ⊤) :
      Summable (flatten Y) := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    simpa only [Index, ENNReal.tsum_sigma', flatten] using hY.ne
  have hExpand (Y : NativePositionWords labels) (hY : Summable (flatten Y)) :
      nativePositionShellTaylorContacts labels geom nativePositionTrimGeometryP d 1 Y 0 lab =
        carry Y + ∑' x, flatten Y x := by
    rw [nativePositionPlaneOrdinaryShellContact_eq_cutSeries, hY.tsum_sigma]
    congr 1
    exact tsum_congr fun r => (hY.sigma_factor r).tsum_sigma.symm
  have hSU := hSum U hU
  have hSV := hSum V hV
  rw [hExpand U hSU, hExpand V hSV, hCarry, add_sub_add_left_eq_sub, ← hSU.tsum_sub hSV]
  simpa only [Index, ENNReal.tsum_sigma', flatten, Pi.sub_apply] using
    (enorm_tsum_le_tsum_enorm (f := flatten U - flatten V))

/-- At one supplied ratio the signed plane contact difference is bounded by
the incoming mass difference whenever the two carry contacts agree. The
individual contracted sums converge absolutely under the same smallness
condition. -/
theorem selectedPositionPlaneOrdinaryShellContact_differenceAtRatio_le_of_commonCarry
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U V : NativePositionWords labels),
      (∀ l k, (labels.directions 0 l k).length ≤ 2) →
      (∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U 0 l).variation) < ⊤) →
      (∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V 0 l).variation) < ⊤) →
      ∀ lab : NativePositionLocalLabel 0,
        lab = .inr nativePositionLocalQuarticColors ∨ nativePositionLocalWordLabels.degree 0 lab = 2 →
      let mass (Y : NativePositionWords labels) (l : I 0) :=
        nativePositionPlaneLabelMass κ ρ R (labels.directions 0 l) (Y 0 l)
      let E := ∑' l, max (mass U l) (mass V l)
      let Δ := ∑' l, mass (U-V) l
      let geom := nativePositionShellGeometryPAtRatio D j z
      let carry (Y : NativePositionWords labels) :=
        ∑' l : I 0, nativePositionContactAmplitude (nativePositionCarryTrim labels l)
          nativePositionTrimGeometryP (labels.colors 0 l) 1 (Y 0 l) lab
      E < ⊤ → ENNReal.ofReal θ * E ≤ 1/2 → carry U = carry V →
      ‖nativePositionShellTaylorContacts labels geom nativePositionTrimGeometryP (1+z) 1 U 0 lab -
        nativePositionShellTaylorContacts labels geom nativePositionTrimGeometryP (1+z) 1 V 0 lab‖ₑ ≤
        (24 * ENNReal.ofReal (((ρ/2)^4)⁻¹) + 72 * ENNReal.ofReal (((ρ/2)^2)⁻¹)) *
          (5 * ENNReal.ofReal (16*Γ/ρ^2) + 560 * ENNReal.ofReal θ * E) * Δ := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hCuts⟩ :=
    selectedPositionPlaneOrdinaryCutContact_differenceMassAtRatio_le P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j z D R hg hz κ ρ hκ hCap hρ I labels U V hDirs hU hV lab hLab mass E Δ geom carry
    hE hSmall hCarry
  have hCuts := hCuts i g j z hg hz κ ρ hκ hCap hρ labels
  have hAbs (Y : NativePositionWords labels)
      (hY : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(Y 0 l).variation) < ⊤)
      (hMass : ∀ l, mass Y l ≤ max (mass U l) (mass V l)) :
      (∑' r : ℕ, ∑' p : Fin (r+1) → I 0,
        ∑' K : {K : NativePositionRetainedSubset (fun k => labels.degree 0 (p k))
          (fun k => labels.colors 0 (p k)) // 0 < K.pairs},
          ‖nativePositionPlaneOrdinaryCutContact labels geom lab Y p K.val‖ₑ) < ⊤ := by
    have hZero (l : I 0) :
        (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂((0 : NativePositionWords labels) 0 l).variation) < ⊤ := by
      simp
    have hYmass : (∑' l, mass Y l) ≤ E := ENNReal.tsum_le_tsum hMass
    have hSmallY : ENNReal.ofReal θ * (∑' l, mass Y l) ≤ 1/2 :=
      (mul_le_mul' le_rfl hYmass).trans hSmall
    have hMassZero (l : I 0) : mass 0 l = 0 := by
      simp [mass, nativePositionPlaneLabelMass]
    have hBound := hCuts Y 0 hDirs hY hZero lab hLab (by
      change ENNReal.ofReal θ * (∑' l, max (mass Y l) (mass 0 l)) ≤ 1/2
      simpa only [hMassZero, max_eq_left (zero_le : (0 : ℝ≥0∞) ≤ _)] using hSmallY)
    change _ ≤ (24 * ENNReal.ofReal (((ρ/2)^4)⁻¹) + 72 * ENNReal.ofReal (((ρ/2)^2)⁻¹)) *
        (5 * ENNReal.ofReal (16*Γ/ρ^2) +
          560 * ENNReal.ofReal θ * (∑' l, max (mass Y l) (mass 0 l))) *
        (∑' l, mass (Y-0) l) at hBound
    have hBound' :
        (∑' r : ℕ, ∑' p : Fin (r+1) → I 0,
          ∑' K : {K : NativePositionRetainedSubset (fun k => labels.degree 0 (p k))
            (fun k => labels.colors 0 (p k)) // 0 < K.pairs},
            ‖nativePositionPlaneOrdinaryCutContact labels geom lab Y p K.val‖ₑ) ≤
        (24 * ENNReal.ofReal (((ρ/2)^4)⁻¹) + 72 * ENNReal.ofReal (((ρ/2)^2)⁻¹)) *
          (5 * ENNReal.ofReal (16*Γ/ρ^2) + 560 * ENNReal.ofReal θ * (∑' l, mass Y l)) *
          (∑' l, mass Y l) := by
      simpa only [geom, planeOrdinaryCutContact_zero, sub_zero, hMassZero, max_eq_left (zero_le : (0 : ℝ≥0∞) ≤ _)] using hBound
    have hYFin := hYmass.trans_lt hE
    exact hBound'.trans_lt (by finiteness)
  exact (ordinaryShellContact_sub_le_of_cutSum labels geom lab U V (1+z)
    (hAbs U hU fun _ => le_max_left ..) (hAbs V hV fun _ => le_max_right ..) hCarry).trans
      (hCuts U V hDirs hU hV lab hLab hSmall)

end TiltedIsing.Impl.Reference.Packet7R1
