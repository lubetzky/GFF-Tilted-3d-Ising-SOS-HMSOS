-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusLine
import Mathlib.Tactic

/-! # A symmetric support-line cap on the actual torus covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped ENNReal

/-- Sum the selected spatially weighted lines with the right coordinate
fixed. The selected period images for distinct left coordinates occupy
disjoint planar displacement fibres. -/
theorem physicalVacuumNativeSite_weightedColumn_le_of_periodization
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (x : HexCoord) {n : ℕ}
    (z : Fin n → HexCoord) (C : Fin n → ℂ)
    (hz : Function.Injective (fun i => (torusFirstStepModeCoordinates (z i) :
      HexCoord ⧸ torusFirstStepModePeriodLattice T)))
    (hC : ∀ i, HasSum (physicalVacuumNativeSiteImage S O j (z i) x) (C i))
    {a : ℝ} (ha : 0 ≤ a) :
    let Γ := torusFirstStepModePeriodLattice T
    let d i := torusFirstStepModeCoordinates (z i) - torusFirstStepModeCoordinates x
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let mass (p : HexCoord) := firstIntegrationSpatialWeight a p * ‖f p‖
    Summable mass →
    (∑ i, firstIntegrationSpatialWeight a (d i + (vacuumTreeShortestShift Γ (d i)).val) * ‖C i‖) ≤
      ∑' p, mass p := by
  intro Γ d f mass hf
  let lift (i : Fin n) (γ : Γ) : HexCoord := d i + γ.val
  have hproj (i : Fin n) (γ : Γ) : (lift i γ : HexCoord ⧸ Γ) = (d i : HexCoord ⧸ Γ) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (by
      convert γ.property using 1
      dsimp only [lift]
      abel)
  have hinj : Function.Injective (fun p : Σ _ : Fin n, Γ => lift p.1 p.2) := by
    rintro ⟨i,p⟩ ⟨k,q⟩ h
    change lift i p = lift k q at h
    have hq' := (hproj i p).symm.trans ((congrArg (fun w : HexCoord => (w : HexCoord ⧸ Γ)) h).trans (hproj k q))
    have hi : i = k := hz (by
      change ((torusFirstStepModeCoordinates (z i) - torusFirstStepModeCoordinates x :
        HexCoord) : HexCoord ⧸ Γ) =
        (torusFirstStepModeCoordinates (z k) - torusFirstStepModeCoordinates x : HexCoord) at hq'
      simp only [QuotientAddGroup.mk_sub] at hq'
      exact sub_left_injective hq')
    subst k
    have hpq : p = q := Subtype.ext (add_left_cancel h)
    rw [hpq]
  let v (i : Fin n) := firstIntegrationSpatialWeight a (d i + (vacuumTreeShortestShift Γ (d i)).val)
  have hdom (i : Fin n) (γ : Γ) :
      v i * ‖physicalVacuumNativeSiteImage S O j (z i) x γ‖ ≤ mass (lift i γ) := by
    rw [physicalVacuumNativeSiteImage_norm_eq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (vacuumTreeShortestShift_length_le Γ (d i) γ)) ha)
  have hrow (i : Fin n) : v i * ‖C i‖ ≤ ∑' γ, mass (lift i γ) := by
    have hs := hf.comp_injective (fun _ _ he => Subtype.ext (add_left_cancel he) :
      Function.Injective (lift i))
    have h₀ : 0 < v i := Real.exp_pos _
    let b (γ : Γ) := ‖physicalVacuumNativeSiteImage S O j (z i) x γ‖
    have hb : Summable b := by
      apply (hs.mul_left (v i)⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro γ
      have h := mul_le_mul_of_nonneg_left (hdom i γ) (inv_nonneg.mpr h₀.le)
      rw [← mul_assoc, inv_mul_cancel₀ h₀.ne', one_mul] at h
      exact h
    have hv := hb.mul_left (v i)
    calc
      _ ≤ v i * (∑' γ, b γ) := mul_le_mul_of_nonneg_left
        (by rw [← (hC i).tsum_eq]; exact norm_tsum_le_tsum_norm hb) h₀.le
      _ ≤ _ := by
        rw [← tsum_mul_left]
        exact hv.tsum_le_tsum (hdom i) hs
  calc
    _ ≤ ∑ i, ∑' γ, mass (lift i γ) := Finset.sum_le_sum (fun i _ => hrow i)
    _ = ∑' p : Σ _ : Fin n, Γ, mass (lift p.1 p.2) := by
      have h : Summable (fun p : Σ _ : Fin n, Γ => mass (lift p.1 p.2)) := hf.comp_injective hinj
      rw [h.tsum_sigma, tsum_fintype]
    _ ≤ _ := tsum_comp_le_tsum_of_inj hf
      (fun p => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hinj

/-- Weighted directed mass for one shortest torus displacement. The covariance
is in the original site-index order. -/
@[expose] noncomputable def vacuumTorusSelectedLineMass (T : RGTorusShape) (a : ℝ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (x y : HexCoord ⧸ rgPeriodLattice T.basis) : ℝ :=
  let d := torusFirstStepModeCoordinates x.out - torusFirstStepModeCoordinates y.out
  firstIntegrationSpatialWeight a (d + (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) d).val) *
    ‖C ((rgBerezinCoordinateIndex T).symm x) ((rgBerezinCoordinateIndex T).symm y)‖

/-- The support-line majorant used for either orientation of a single
selected torus contraction. The Wick orientation factor is separate. -/
@[expose] noncomputable def vacuumTorusSelectedSupportLine (T : RGTorusShape) (a : ℝ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (x y : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
  ENNReal.ofReal (vacuumTorusSelectedLineMass T a C x.1 y.1 + vacuumTorusSelectedLineMass T a C y.1 x.1)

/-- The two orientations and two colours of the finite support-line
majorant cost four times the weighted absorbed planar covariance mass. -/
theorem vacuumTorusSelectedSupportLine_row_le_of_periodization
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (hC : ∀ i k,
      HasSum (physicalVacuumNativeSiteImage S O j (rgBerezinCoordinateIndex T i).out
        (rgBerezinCoordinateIndex T k).out) (C i k))
    {a M : ℝ} (ha : 0 ≤ a)
    (hM : let f (d : HexCoord) := firstIntegrationSpatialWeight a d *
          ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖
      Summable f ∧ (∑' d, f d) ≤ M) :
    ∀ x,
      (∑' z, vacuumTorusSelectedSupportLine T a C x z) ≤ ENNReal.ofReal (4*M) := by
  classical
  intro x
  let I := rgBerezinCoordinateIndex T
  let z (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) : HexCoord := (I i).out
  have hz : Function.Injective (fun i => (torusFirstStepModeCoordinates (z i) :
      HexCoord ⧸ torusFirstStepModePeriodLattice T)) := by
    intro i k h
    apply I.injective
    change torusFirstStepModeQuotientEquiv T (z i : HexCoord ⧸ rgPeriodLattice T.basis) =
      torusFirstStepModeQuotientEquiv T (z k : HexCoord ⧸ rgPeriodLattice T.basis) at h
    exact (Quotient.out_eq (I i)).symm.trans
      (((torusFirstStepModeQuotientEquiv T).injective h).trans (Quotient.out_eq (I k)))
  have hl (q : HexCoord ⧸ rgPeriodLattice T.basis) :
      (∑ r, vacuumTorusSelectedLineMass T a C q r) ≤ M := by
    rw [← I.sum_comp]
    have h := physicalVacuumNativeSite_weightedRow_le_of_periodization S O j q.out z
      (C (I.symm q)) hz (fun i => by simpa only [I, z, Equiv.apply_symm_apply] using hC (I.symm q) i)
      ha hM.1
    exact (show _ ≤ _ from by
      simpa only [vacuumTorusSelectedLineMass, I, z, Equiv.symm_apply_apply] using h).trans hM.2
  have hr (q : HexCoord ⧸ rgPeriodLattice T.basis) :
      (∑ r, vacuumTorusSelectedLineMass T a C r q) ≤ M := by
    rw [← I.sum_comp]
    have h := physicalVacuumNativeSite_weightedColumn_le_of_periodization S O j q.out z
      (fun i => C i (I.symm q)) hz
      (fun i => by simpa only [I,z,Equiv.apply_symm_apply] using hC i (I.symm q))
      ha hM.1
    exact (show _ ≤ _ from by
      simpa only [vacuumTorusSelectedLineMass, I, z, Equiv.symm_apply_apply] using h).trans hM.2
  have hnonneg (q r : HexCoord ⧸ rgPeriodLattice T.basis) : 0 ≤ vacuumTorusSelectedLineMass T a C q r :=
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  let f (q : HexCoord ⧸ rgPeriodLattice T.basis) :=
    vacuumTorusSelectedLineMass T a C x.1 q + vacuumTorusSelectedLineMass T a C q x.1
  have hf (q : HexCoord ⧸ rgPeriodLattice T.basis) : 0 ≤ f q := add_nonneg (hnonneg _ _) (hnonneg _ _)
  change (∑' z : (HexCoord ⧸ rgPeriodLattice T.basis) × Bool, ENNReal.ofReal (f z.1)) ≤ _
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype, Fintype.sum_bool, ← ENNReal.ofReal_add (hf _) (hf _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => add_nonneg (hf q) (hf q))]
  apply ENNReal.ofReal_le_ofReal
  simp only [f, Finset.sum_add_distrib]
  linarith [hl x.1, hr x.1]

/-- The minimal displacement length depends only on the relative quotient
class. The two possible choices of a shortest lift can differ at a tie. -/
theorem vacuumTreeShortestShift_length_add_period (Γ : AddSubgroup HexCoord)
    (x : HexCoord) (p : Γ) :
    momentumNorm (rgIntegerDisplacement (x + p.val + (vacuumTreeShortestShift Γ (x + p.val)).val)) =
      momentumNorm (rgIntegerDisplacement (x + (vacuumTreeShortestShift Γ x).val)) := by
  apply le_antisymm
  · have h := vacuumTreeShortestShift_length_le Γ (x + p.val) (vacuumTreeShortestShift Γ x - p)
    refine h.trans_eq (congrArg (fun d => momentumNorm (rgIntegerDisplacement d)) ?_)
    change x + p.val + ((vacuumTreeShortestShift Γ x).val - p.val) = x + (vacuumTreeShortestShift Γ x).val
    abel
  · have h := vacuumTreeShortestShift_length_le Γ x (p + vacuumTreeShortestShift Γ (x + p.val))
    refine h.trans_eq (congrArg (fun d => momentumNorm (rgIntegerDisplacement d)) ?_)
    change x + (p.val + (vacuumTreeShortestShift Γ (x + p.val)).val) =
      x + p.val + (vacuumTreeShortestShift Γ (x + p.val)).val
    rw [add_assoc]

/-- The torus weighted line cap applies to the reference lift of any
selected occurrence pair after projecting both positions to the grid. -/
theorem vacuumTorusSelectedLineMass_eq_of_positions (T : RGTorusShape) (a : ℝ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (x y : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (hx : (x : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i)
    (hy : (y : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k) :
    let d := torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates y
    vacuumTorusSelectedLineMass T a C (rgBerezinCoordinateIndex T i) (rgBerezinCoordinateIndex T k) =
      firstIntegrationSpatialWeight a (d + (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) d).val) *
        ‖C i k‖ := by
  intro d
  let x₀ := (rgBerezinCoordinateIndex T i).out
  let y₀ := (rgBerezinCoordinateIndex T k).out
  let Γ := rgPeriodLattice T.basis
  have hdx : x-x₀ ∈ Γ := QuotientAddGroup.eq_iff_sub_mem.mp (hx.trans (Quotient.out_eq _).symm)
  have hdy : y-y₀ ∈ Γ := QuotientAddGroup.eq_iff_sub_mem.mp (hy.trans (Quotient.out_eq _).symm)
  let γ : rgPeriodLattice T.basis := ⟨(x-x₀)-(y-y₀), sub_mem hdx hdy⟩
  let d₀ := torusFirstStepModeCoordinates x₀ - torusFirstStepModeCoordinates y₀
  have hd : d = d₀ + (torusFirstStep_periodModeEquiv T γ).val := by
    change d = d₀ + torusFirstStepModeCoordinates γ.val
    rw [show γ.val = (x-x₀)-(y-y₀) from rfl, map_sub, map_sub, map_sub]
    dsimp only [d,d₀]
    abel
  have h := vacuumTreeShortestShift_length_add_period _ d₀ (torusFirstStep_periodModeEquiv T γ)
  rw [← hd] at h
  simp only [vacuumTorusSelectedLineMass, Equiv.symm_apply_apply]
  change firstIntegrationSpatialWeight a (d₀ + (vacuumTreeShortestShift _ d₀).val) * ‖C i k‖ = _
  unfold firstIntegrationSpatialWeight
  exact congrArg (fun t => Real.exp (a * Real.sqrt t) * ‖C i k‖) h.symm

end TiltedIsing.Impl.RG.Packet3

